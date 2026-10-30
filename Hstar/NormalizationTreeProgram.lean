module

public import Hstar.CertificateTreeOperations
public import Hstar.ReplaceTreeProgram
public import Hstar.DecorationListTreeProgram
public import Hstar.SyntaxListTreeProgram
public import Hstar.TreeNormalizationCode

/-!
# The concrete recursive normalization-certificate validator

Single certificates and certificate lists share one recursive program,
selected by a Scott tag. The clauses below implement the host decoder's
finite syntax and side-condition checks. Every finite certificate input has
a proved execution agreeing exactly with the typed decoder, including
rejection of malformed or mismatched data. Computing normal output and
admission from the validated certificate remains a separate obligation.
-/

@[expose] public section

namespace Hstar.TreeCode

def normalizationInput {n : Nat} (t : CutProgram n) (args : List (CutProgram n)) (proof : QuotedTree) : QuotedTree :=
  .node .leaf (.node (nat n) (.node (program t) (.node (list program args) proof)))

def normalizationsInput {n : Nat} (args : List (CutProgram n)) (proof : QuotedTree) : QuotedTree :=
  .node (.node .leaf .leaf) (.node (nat n) (.node (list program args) proof))

theorem projection_injective : Function.Injective projection := by
  intro p q h
  have he := congrArg getProjection h
  simpa only [getProjection_projection, Option.some.injEq] using he

theorem program_injective {n : Nat} : Function.Injective (program (n := n)) := by
  intro t u h
  have he := congrArg (getProgram n) h
  simpa only [getProgram_program, Option.some.injEq] using he

theorem list_injective {α : Type} {encode : α → QuotedTree} (hi : Function.Injective encode) :
    Function.Injective (list encode) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all [list]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have he := QuotedTree.node.inj h
      exact congrArg₂ List.cons (hi he.1) (ih he.2)

def attachOption (k : Nat) (head : QuotedTree) : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node _ tail => .node .leaf (tag k (.node head tail))

def attachTripleOption (k : Nat) (a b c : QuotedTree) : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node _ tail => .node .leaf (tag k (.node a (.node b (.node c tail))))

end Hstar.TreeCode

namespace Hstar.TreeExpr

def syntaxTag {n : Nat} (k : Nat) (payload : TreeExpr n) : TreeExpr n := .node (.literal (TreeCode.nat k)) payload

def weaken {n : Nat} (e : TreeExpr n) : TreeExpr (n + 1) := e.rename Fin.succ

def weaken2 {n : Nat} (e : TreeExpr n) : TreeExpr (n + 2) := e.rename (fun i => i.succ.succ)

def guardLeaf {n : Nat} (test body : TreeExpr n) : TreeExpr n := .branch test body .leaf

def guardNode {n : Nat} (test body : TreeExpr n) : TreeExpr n := choose test body .leaf

def normalizationCall {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  .recur (.node .leaf (.node scope (.node source (.node args proof))))

def normalizationsCall {n : Nat} (scope args proof : TreeExpr n) : TreeExpr n :=
  .recur (.node (.node .leaf .leaf) (.node scope (.node args proof)))

def normalBot {n : Nat} (source : TreeExpr n) : TreeExpr n :=
  guardTag 1 source (.literal (TreeCode.acceptTag 0))

def normalTop {n : Nat} (source : TreeExpr n) : TreeExpr n :=
  guardTag 2 source (.literal (TreeCode.acceptTag 1))

def normalVar {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  guardTag 0 source (taggedOption 2 (normalizationsCall scope args proof))

def normalApp {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  guardTag 3 source (taggedOption 3 (normalizationCall scope (left (right source))
    (.node (right (right source)) args) proof))

def normalLam {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  guardTag 5 source (guardLeaf args (taggedOption 4
    (normalizationCall (.node .leaf scope) (right source) .leaf proof)))

def normalBeta {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  guardTag 5 source (.branch args .leaf (taggedOption 5 (normalizationCall scope.weaken2
    (.invoke replaceProgram (triple .leaf (.var 1) (right source.weaken2))) (.var 0) proof.weaken2)))

def normalKon {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  guardTag 6 source (guardLeaf args (taggedOption 6 (normalizationCall scope (right source) .leaf proof)))

def normalDrop {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  guardTag 6 source (.branch args .leaf (taggedOption 7
    (normalizationCall scope.weaken2 (right source.weaken2) (.var 0) proof.weaken2)))

def normalJoin {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  guardTag 4 source (.branch proof .leaf (taggedPairOptions 8
    (normalizationCall scope.weaken2 (left (right source.weaken2)) args.weaken2 (.var 1))
    (normalizationCall scope.weaken2 (right (right source.weaken2)) args.weaken2 (.var 0))))

def normalProject {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  let tail := right proof
  let proofTail := right tail
  let decorationTail := right proofTail
  let oldSource := left proof
  let oldArgs := left tail
  let oldProof := left proofTail
  let decorationProof := left decorationTail
  let decorationsProof := right decorationTail
  guardNode proof (guardNode tail (guardNode proofTail (guardNode decorationTail
    (bindOption (.invoke programParser (.node scope oldSource))
      (bindOption (.invoke programListParser (.node scope.weaken oldArgs.weaken))
        (bindOption (normalizationCall scope.weaken.weaken (.var 1) (.var 0) oldProof.weaken.weaken)
          (bindOption (.invoke decorationParser
              (triple (.var 2) source.weaken.weaken.weaken decorationProof.weaken.weaken.weaken))
            (bindOption (.invoke decorationListParser
                (triple (.var 2) args.weaken.weaken.weaken.weaken decorationsProof.weaken.weaken.weaken.weaken))
              (some (syntaxTag 9 (.node (.var 4) (.node (.var 3) (.node (.var 2) (.node (.var 1) (.var 0)))))))))))))))

def normalArrow {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  guardTag 7 source (guardTag 3 (left (right source))
    (.branch args .leaf (.branch proof.weaken2 .leaf
      (bindOption (.invoke projectionListParser (.node .leaf (.var 1)))
        (let src := source.weaken2.weaken2.weaken
         let arrow := left (right src)
         let domain := left (right arrow)
         let codomain := right (right arrow)
         let function := right (right src)
         guardEqual (.invoke projectionChainProgram (.var 0)) domain
           (bindOption (normalizationCall scope.weaken2.weaken2.weaken
               (syntaxTag 7 (.node codomain (syntaxTag 3 (.node function
                 (.invoke programChainProgram (.node (.var 0) (.var 4)))))))
               (.var 3) (.var 1))
             (some (syntaxTag 10 (.node (.var 1) (.var 0))))))))))

def normalIgnorePartial {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  guardTag 7 source (.branch proof .leaf
    (bindOption (.invoke programListParser (.node scope.weaken2 (.var 1)))
      (let src := source.weaken2.weaken
       let zeros : TreeExpr (n + 2 + 1) := .var 0
       choose (.invoke allZeroesProgram zeros)
         (choose (.invoke lengthLEProgram (.node args.weaken2.weaken zeros))
           (guardEqual (left (right src)) (.invoke botMaskProgram (.invoke listLengthProgram zeros))
             (bindOption (normalizationCall scope.weaken2.weaken
                 (.invoke programAppsProgram (.node (right (right src)) zeros)) .leaf (.var 1))
               (some (syntaxTag 11 (.node (.var 1) (.var 0)))))) .leaf) .leaf)))

def normalIgnoreFull {n : Nat} (scope source args proof : TreeExpr n) : TreeExpr n :=
  let tail := right proof
  let proofTail := right tail
  let zerosRaw := left proof
  let frontRaw := left tail
  let restRaw := left proofTail
  let childProof := right proofTail
  guardTag 7 source (guardNode proof (guardNode tail (guardNode proofTail
    (bindOption (.invoke programListParser (.node scope zerosRaw))
      (bindOption (.invoke programListParser (.node scope.weaken frontRaw.weaken))
        (bindOption (.invoke programListParser (.node scope.weaken.weaken restRaw.weaken.weaken))
          (let scope' := scope.weaken.weaken.weaken
           let src := source.weaken.weaken.weaken
           let args' := args.weaken.weaken.weaken
           let h := childProof.weaken.weaken.weaken
           let zeros : TreeExpr (n + 1 + 1 + 1) := .var 2
           let front : TreeExpr (n + 1 + 1 + 1) := .var 1
           let rest : TreeExpr (n + 1 + 1 + 1) := .var 0
           choose (.invoke allZeroesProgram zeros)
             (choose (.invoke lengthEQProgram (.node front zeros))
               (guardEqual (.invoke listAppendProgram (.node front rest)) args'
                 (guardEqual (left (right src)) (.invoke botMaskProgram (.invoke listLengthProgram zeros))
                   (bindOption (normalizationCall scope'
                       (.invoke programAppsProgram (.node (right (right src)) zeros)) rest h)
                     (some (syntaxTag 12 (.node (.var 3) (.node (.var 2) (.node (.var 1) (.var 0))))))))) .leaf) .leaf)))))))

def normalizationClauses {n : Nat} (scope source args proof : TreeExpr n) : List (QuotedTree × TreeExpr n) :=
  [(TreeCode.nat 0, normalBot source), (TreeCode.nat 1, normalTop source),
   (TreeCode.nat 2, normalVar scope source args proof), (TreeCode.nat 3, normalApp scope source args proof),
   (TreeCode.nat 4, normalLam scope source args proof), (TreeCode.nat 5, normalBeta scope source args proof),
   (TreeCode.nat 6, normalKon scope source args proof), (TreeCode.nat 7, normalDrop scope source args proof),
   (TreeCode.nat 8, normalJoin scope source args proof), (TreeCode.nat 9, normalProject scope source args proof),
   (TreeCode.nat 10, normalArrow scope source args proof),
   (TreeCode.nat 11, normalIgnorePartial scope source args proof),
   (TreeCode.nat 12, normalIgnoreFull scope source args proof)]

def normalizationSingle : TreeExpr 3 :=
  .branch (.var 0) .leaf (.branch (.var 0) .leaf (.branch (.var 0) .leaf (.branch (.var 0) .leaf
    (dispatch (.var 1) (normalizationClauses (.var 7) (.var 5) (.var 3) (.var 0))))))

def normalizationList : TreeExpr 5 :=
  .branch (.var 2) .leaf (.branch (.var 0) .leaf
    (.branch (.var 0)
      (guardLeaf (.var 1) (.literal (.node .leaf .leaf)))
      (.branch (.var 3) .leaf (pairOptionValues
        (normalizationCall (.var 7) (.var 1) .leaf (.var 3))
        (normalizationsCall (.var 7) (.var 0) (.var 2))))))

def normalizationParser : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1) normalizationSingle normalizationList)

theorem Eval.syntaxTag {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {k : Nat} {e : TreeExpr m} {value : QuotedTree} (h : Eval program env e value) :
    Eval program env (TreeExpr.syntaxTag k e) (TreeCode.tag k value) := .node (.literal _ _) h

theorem Eval.normalizationCall {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {scope source args proof : TreeExpr m} {t : CutProgram n} {xs : List (CutProgram n)} {input value : QuotedTree}
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env args (TreeCode.list TreeCode.program xs)) (hp : Eval program env proof input)
    (hr : Eval program (fun _ => TreeCode.normalizationInput t xs input) program value) :
    Eval program env (TreeExpr.normalizationCall scope source args proof) value :=
  .recur (.node (.leaf _) (.node hn (.node ht (.node ha hp)))) hr

theorem Eval.normalizationsCall {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {scope args proof : TreeExpr m} {xs : List (CutProgram n)} {input value : QuotedTree}
    (hn : Eval program env scope (TreeCode.nat n))
    (ha : Eval program env args (TreeCode.list TreeCode.program xs)) (hp : Eval program env proof input)
    (hr : Eval program (fun _ => TreeCode.normalizationsInput xs input) program value) :
    Eval program env (TreeExpr.normalizationsCall scope args proof) value :=
  .recur (.node (.node (.leaf _) (.leaf _)) (.node hn (.node ha hp))) hr

theorem Eval.guardTag_accept {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {k : Nat} {test body : TreeExpr m} {x value : QuotedTree}
    (ht : Eval program env test x) (h : x.hasTag k = true) (hb : Eval program env body value) :
    Eval program env (TreeExpr.guardTag k test body) value := by
  have he := Eval.equal (Eval.first ht) (Eval.literal env (TreeCode.nat k))
  change Eval program env _ (TreeFunction.boolean (x.hasTag k)) at he
  rw [h] at he
  exact .choose_true he hb

theorem Eval.guardTag_reject {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {k : Nat} {test body : TreeExpr m} {x : QuotedTree}
    (ht : Eval program env test x) (h : x.hasTag k = false) :
    Eval program env (TreeExpr.guardTag k test body) .leaf := by
  have he := Eval.equal (Eval.first ht) (Eval.literal env (TreeCode.nat k))
  change Eval program env _ (TreeFunction.boolean (x.hasTag k)) at he
  rw [h] at he
  exact .choose_false he (.leaf _)

theorem Eval.guardEqual_accept {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {a b body : TreeExpr m} {x y value : QuotedTree}
    (ha : Eval program env a x) (hb : Eval program env b y) (h : x = y)
    (hc : Eval program env body value) : Eval program env (TreeExpr.guardEqual a b body) value := by
  subst y
  have he := Eval.equal ha hb
  rw [beq_self_eq_true] at he
  exact .choose_true he hc

theorem Eval.guardEqual_reject {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {a b body : TreeExpr m} {x y : QuotedTree}
    (ha : Eval program env a x) (hb : Eval program env b y) (h : x ≠ y) :
    Eval program env (TreeExpr.guardEqual a b body) .leaf := by
  have he := Eval.equal ha hb
  rw [beq_eq_false_iff_ne.mpr h] at he
  exact .choose_false he (.leaf _)

theorem Eval.attachOption {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {k : Nat} {a b : TreeExpr m} {x y : QuotedTree}
    (ha : Eval program env a x) (hb : Eval program env b y) :
    Eval program env (bindOption b (some (TreeExpr.syntaxTag k (.node a.weaken (.var 0)))))
      (TreeCode.attachOption k x y) := by
  cases y with
  | leaf => exact .bindOption_none hb
  | node mark y => exact .bindOption_some hb (.node (.leaf _) (.syntaxTag (.node (ha.rename Fin.succ (Fin.cases y env) (fun _ => rfl)) (.var _ 0))))

theorem Eval.attachTripleOption {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {k : Nat} {a b c d : TreeExpr m} {w x y z : QuotedTree}
    (ha : Eval program env a w) (hb : Eval program env b x)
    (hc : Eval program env c y) (hd : Eval program env d z) :
    Eval program env (bindOption d (some (TreeExpr.syntaxTag k
      (.node a.weaken (.node b.weaken (.node c.weaken (.var 0)))))))
      (TreeCode.attachTripleOption k w x y z) := by
  cases z with
  | leaf => exact .bindOption_none hd
  | node mark z =>
    apply Eval.bindOption_some hd
    exact .node (.leaf _) (.syntaxTag (.node
      (ha.rename Fin.succ (Fin.cases z env) (fun _ => rfl)) (.node
        (hb.rename Fin.succ (Fin.cases z env) (fun _ => rfl)) (.node
          (hc.rename Fin.succ (Fin.cases z env) (fun _ => rfl)) (.var _ 0)))))

theorem Eval.parseProgram {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {scope raw : TreeExpr m} {input : QuotedTree}
    (hn : Eval program env scope (TreeCode.nat n)) (hx : Eval program env raw input) :
    Eval program env (.invoke programParser (.node scope raw))
      (TreeCode.optional TreeCode.program (TreeCode.getProgram n input)) := by
  apply Eval.invoke (.node hn hx)
  rw [← TreeCode.parsedProgram_correct]
  exact programParser_executes n input

theorem Eval.parseDecoration {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {source target raw : TreeExpr m} {s t : CutProgram n} {input : QuotedTree}
    (hs : Eval program env source (TreeCode.program s)) (ht : Eval program env target (TreeCode.program t))
    (hx : Eval program env raw input) :
    Eval program env (.invoke decorationParser (TreeExpr.triple source target raw))
      (TreeCode.optional TreeCode.decoration (TreeCode.getDecoration s t input)) := by
  apply Eval.invoke (.triple hs ht hx)
  rw [← TreeCode.parsedDecoration_correct]
  exact decorationParser_executes _ _ input

/-- Recursive calls may change source and scope, but always consume certificate data. -/
structure NormalizationBelow (program : TreeExpr 1) (bound : Nat) : Prop where
  single : ∀ {n : Nat} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree),
    sizeOf input < bound → Eval program (fun _ => TreeCode.normalizationInput t args input) program
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args input))
  list : ∀ {n : Nat} (args : List (CutProgram n)) (input : QuotedTree),
    sizeOf input < bound → Eval program (fun _ => TreeCode.normalizationsInput args input) program
      (TreeCode.optional TreeCode.normalizations (TreeCode.getNormalizations args input))

theorem Eval.weaken {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {e : TreeExpr m} {v : QuotedTree} (h : Eval program env e v) (x : QuotedTree) :
    Eval program (Fin.cases x env) e.weaken v := h.rename _ _ (fun _ => rfl)

theorem Eval.weaken2 {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {e : TreeExpr m} {v : QuotedTree} (h : Eval program env e v) (x y : QuotedTree) :
    Eval program (Fin.cases y (Fin.cases x env)) e.weaken2 v := h.rename _ _ (fun _ => rfl)

theorem normalBot_executes {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {source : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (ht : Eval program env source (TreeCode.program t)) :
    Eval program env (normalBot source)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 0 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;>
    simpa [normalBot, TreeCode.program, TreeCode.tag, QuotedTree.hasTag, QuotedTree.first,
      TreeCode.optional, TreeCode.normalization, TreeCode.nat, TreeCode.acceptTag] using
      (Eval.guardTag (k := 1) ht (Eval.literal env (TreeCode.acceptTag 0)))

theorem normalTop_executes {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {source : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (ht : Eval program env source (TreeCode.program t)) :
    Eval program env (normalTop source)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 1 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;>
    simpa [normalTop, TreeCode.program, TreeCode.tag, QuotedTree.hasTag, QuotedTree.first,
      TreeCode.optional, TreeCode.normalization, TreeCode.nat, TreeCode.acceptTag] using
      (Eval.guardTag (k := 2) ht (Eval.literal env (TreeCode.acceptTag 1)))

theorem normalVar_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalVar scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 2 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;> try (exact Eval.guardTag_reject (k := 0) ht (by rfl))
  case var v =>
    apply Eval.guardTag_accept ht (by rfl)
    have hrec := Eval.normalizationsCall hn ha hp (ih.list args input hs)
    have hmap := Eval.taggedOption (k := 2) hrec
    cases h : TreeCode.getNormalizations args input <;>
      simpa [h, TreeCode.mapOption, TreeCode.optional, TreeCode.normalization] using hmap

theorem normalApp_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalApp scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 3 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;> try (exact Eval.guardTag_reject (k := 3) ht (by rfl))
  case app f x =>
    apply Eval.guardTag_accept ht (by rfl)
    have hrec := Eval.normalizationCall hn (Eval.first (Eval.second ht)) (Eval.node (Eval.second (Eval.second ht)) ha) hp (ih.single f (x :: args) input hs)
    have hmap := Eval.taggedOption (k := 3) hrec
    cases h : TreeCode.getNormalization f (x :: args) input <;>
      simpa [h, TreeCode.mapOption, TreeCode.optional, TreeCode.normalization] using hmap

theorem normalLam_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalLam scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 4 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;> try (exact Eval.guardTag_reject (k := 5) ht (by rfl))
  case lam body =>
    apply Eval.guardTag_accept ht (by rfl)
    cases args with
    | nil =>
      apply Eval.branchLeaf ha
      have hrec := Eval.normalizationCall (Eval.node (Eval.leaf _) hn) (Eval.second ht) (Eval.leaf _) hp (ih.single body [] input hs)
      have hmap := Eval.taggedOption (k := 4) hrec
      cases h : TreeCode.getNormalization body [] input <;>
        simpa [h, TreeCode.mapOption, TreeCode.optional, TreeCode.normalization] using hmap
    | cons x xs => exact .branchNode ha (.leaf _)

theorem normalKon_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalKon scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 6 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;> try (exact Eval.guardTag_reject (k := 6) ht (by rfl))
  case kon body =>
    apply Eval.guardTag_accept ht (by rfl)
    cases args with
    | nil =>
      apply Eval.branchLeaf ha
      have hrec := Eval.normalizationCall hn (Eval.second ht) (Eval.leaf _) hp (ih.single body [] input hs)
      have hmap := Eval.taggedOption (k := 6) hrec
      cases h : TreeCode.getNormalization body [] input <;>
        simpa [h, TreeCode.mapOption, TreeCode.optional, TreeCode.normalization] using hmap
    | cons x xs => exact .branchNode ha (.leaf _)

theorem normalBeta_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalBeta scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 5 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;> try (exact Eval.guardTag_reject (k := 5) ht (by rfl))
  case lam body =>
    apply Eval.guardTag_accept ht (by rfl)
    cases args with
    | nil => exact .branchLeaf ha (.leaf _)
    | cons x xs =>
      apply Eval.branchNode ha
      have hn' := hn.weaken2 (TreeCode.program x) (TreeCode.list TreeCode.program xs)
      have ht' := ht.weaken2 (TreeCode.program x) (TreeCode.list TreeCode.program xs)
      have hp' := hp.weaken2 (TreeCode.program x) (TreeCode.list TreeCode.program xs)
      have hb := Eval.invoke (Eval.triple (Eval.leaf _) (Eval.var _ 1) (Eval.second ht'))
        (betaProgram_executes x body)
      have hrec := Eval.normalizationCall hn' hb (Eval.var _ 0) hp' (ih.single (body.substZero x) xs input hs)
      have hmap := Eval.taggedOption (k := 5) hrec
      cases h : TreeCode.getNormalization (body.substZero x) xs input <;>
        simpa [h, TreeCode.mapOption, TreeCode.optional, TreeCode.normalization] using hmap

theorem normalDrop_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalDrop scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 7 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;> try (exact Eval.guardTag_reject (k := 6) ht (by rfl))
  case kon body =>
    apply Eval.guardTag_accept ht (by rfl)
    cases args with
    | nil => exact .branchLeaf ha (.leaf _)
    | cons x xs =>
      apply Eval.branchNode ha
      have hn' := hn.weaken2 (TreeCode.program x) (TreeCode.list TreeCode.program xs)
      have ht' := ht.weaken2 (TreeCode.program x) (TreeCode.list TreeCode.program xs)
      have hp' := hp.weaken2 (TreeCode.program x) (TreeCode.list TreeCode.program xs)
      have hrec := Eval.normalizationCall hn' (Eval.second ht') (Eval.var _ 0) hp' (ih.single body xs input hs)
      have hmap := Eval.taggedOption (k := 7) hrec
      cases h : TreeCode.getNormalization body xs input <;>
        simpa [h, TreeCode.mapOption, TreeCode.optional, TreeCode.normalization] using hmap

theorem normalJoin_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalJoin scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 8 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;> try (exact Eval.guardTag_reject (k := 4) ht (by rfl))
  case join f g =>
    apply Eval.guardTag_accept ht (by rfl)
    cases input with
    | leaf => exact .branchLeaf hp (.leaf _)
    | node h k =>
      apply Eval.branchNode hp
      have hn' := hn.weaken2 h k
      have ht' := ht.weaken2 h k
      have ha' := ha.weaken2 h k
      have hf := Eval.normalizationCall hn' (Eval.first (Eval.second ht')) ha' (Eval.var _ 1)
        (ih.single f args h (by have := hs; simp_all only [QuotedTree.node.sizeOf_spec]; omega))
      have hg := Eval.normalizationCall hn' (Eval.second (Eval.second ht')) ha' (Eval.var _ 0)
        (ih.single g args k (by have := hs; simp_all only [QuotedTree.node.sizeOf_spec]; omega))
      have hpair := Eval.taggedPairOptions_raw (k := 8) hf hg
      cases hf' : TreeCode.getNormalization f args h <;>
        cases hg' : TreeCode.getNormalization g args k <;>
        simpa [hf', hg', TreeCode.optional, TreeCode.mergeOptions, TreeCode.normalization] using hpair

set_option linter.unusedSimpArgs false in
theorem normalProject_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalProject scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 9 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases input with
  | leaf => exact .choose_false hp (.leaf _)
  | node rawSource tail =>
    apply Eval.choose_true hp
    cases tail with
    | leaf => exact .choose_false (.second hp) (.leaf _)
    | node rawArgs proofTail =>
      apply Eval.choose_true (.second hp)
      cases proofTail with
      | leaf => exact .choose_false (.second (.second hp)) (.leaf _)
      | node child decorationTail =>
        apply Eval.choose_true (.second (.second hp))
        cases decorationTail with
        | leaf => exact .choose_false (.second (.second (.second hp))) (.leaf _)
        | node d ds =>
          apply Eval.choose_true (.second (.second (.second hp)))
          have hsrc := Eval.parseProgram hn (.first hp)
          simp only [QuotedTree.first] at hsrc
          cases hsrc' : TreeCode.getProgram n rawSource with
          | none =>
            simp only [Option.bind_eq_bind, hsrc', Option.bind_none, TreeCode.optional]
            exact .bindOption_none (by simpa [hsrc', TreeCode.optional] using hsrc)
          | some oldSource =>
            simp only [Option.bind_eq_bind, hsrc', Option.bind_some]
            apply Eval.bindOption_some (by simpa [hsrc', TreeCode.optional] using hsrc)
            let sCode := TreeCode.program oldSource
            have hargs := Eval.invoke (.node (hn.weaken sCode) ((Eval.first (Eval.second hp)).weaken sCode))
              (programListParser_executes n rawArgs)
            cases hargs' : TreeCode.getList (TreeCode.getProgram n) rawArgs with
            | none =>
              simp only [hargs', Option.bind_none, TreeCode.optional]
              exact .bindOption_none (by simpa [hargs', TreeCode.optional] using hargs)
            | some oldArgs =>
              simp only [hargs', Option.bind_some]
              apply Eval.bindOption_some (by simpa [hargs', TreeCode.optional] using hargs)
              let aCode := TreeCode.list TreeCode.program oldArgs
              have hc := Eval.normalizationCall ((hn.weaken sCode).weaken aCode) (Eval.var _ 1) (Eval.var _ 0)
                (((Eval.first (Eval.second (Eval.second hp))).weaken sCode).weaken aCode)
                (ih.single oldSource oldArgs child (by have := hs; simp_all only [QuotedTree.node.sizeOf_spec]; omega))
              cases hc' : TreeCode.getNormalization oldSource oldArgs child with
              | none =>
                simp only [hargs', Option.bind_none, TreeCode.optional]
                exact .bindOption_none (by simpa [hc', TreeCode.optional] using hc)
              | some cert =>
                simp only [hargs', Option.bind_some]
                apply Eval.bindOption_some (by simpa [hc', TreeCode.optional] using hc)
                let cCode := TreeCode.normalization cert
                have hd := Eval.parseDecoration (Eval.var _ 2) (((ht.weaken sCode).weaken aCode).weaken cCode)
                  ((((Eval.first (Eval.second (Eval.second (Eval.second hp)))).weaken sCode).weaken aCode).weaken cCode)
                simp only [QuotedTree.first, QuotedTree.second] at hd
                cases hd' : TreeCode.getDecoration oldSource t d with
                | none =>
                  simp only [hargs', Option.bind_none, TreeCode.optional]
                  exact .bindOption_none (by simpa [hd', TreeCode.optional] using hd)
                | some deco =>
                  simp only [hargs', Option.bind_some]
                  apply Eval.bindOption_some (by simpa [hd', TreeCode.optional] using hd)
                  let dCode := TreeCode.decoration deco
                  have hds := Eval.invoke (Eval.triple (Eval.var _ 2)
                    ((((ha.weaken sCode).weaken aCode).weaken cCode).weaken dCode)
                    (((((Eval.second (Eval.second (Eval.second (Eval.second hp)))).weaken sCode).weaken aCode).weaken cCode).weaken dCode))
                    (decorationListParser_executes oldArgs args ds)
                  cases hds' : TreeCode.getDecorations oldArgs args ds with
                  | none =>
                    simp only [hds', Option.bind_none, TreeCode.optional]
                    exact .bindOption_none (by simpa [hds', TreeCode.optional] using hds)
                  | some decos =>
                    simp only [hds', Option.bind_some, TreeCode.optional, TreeCode.normalization]
                    apply Eval.bindOption_some (by simpa [hds', TreeCode.optional] using hds)
                    exact .node (.leaf _) (.syntaxTag (.node (.var _ 4)
                      (.node (.var _ 3) (.node (.var _ 2) (.node (.var _ 1) (.var _ 0))))))

theorem normalArrow_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalArrow scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 10 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;> try (exact Eval.guardTag_reject (k := 7) ht (by rfl))
  case cut p f =>
    apply Eval.guardTag_accept ht (by rfl)
    cases p <;> try (exact Eval.guardTag_reject (k := 3) (.first (.second ht)) (by rfl))
    case arrow a b =>
      apply Eval.guardTag_accept (.first (.second ht)) (by rfl)
      cases args with
      | nil => exact .branchLeaf ha (.leaf _)
      | cons x xs =>
        apply Eval.branchNode ha
        have hp2 := hp.weaken2 (TreeCode.program x) (TreeCode.list TreeCode.program xs)
        cases input with
        | leaf => exact .branchLeaf hp2 (.leaf _)
        | node rawChain child =>
          apply Eval.branchNode hp2
          have hn4 := (hn.weaken2 (TreeCode.program x) (TreeCode.list TreeCode.program xs)).weaken2 rawChain child
          have ht4 := (ht.weaken2 (TreeCode.program x) (TreeCode.list TreeCode.program xs)).weaken2 rawChain child
          let env4 : Fin (m + 2 + 2) → QuotedTree := Fin.cases child (Fin.cases rawChain
            (Fin.cases (TreeCode.list TreeCode.program xs) (Fin.cases (TreeCode.program x) env)))
          have hchain := Eval.invoke (program := program) (Eval.node (Eval.leaf _) (Eval.var env4 1))
            (projectionListParser_executes .leaf rawChain)
          cases hchain' : TreeCode.getList TreeCode.getProjection rawChain with
          | none =>
            simp only [hchain', Option.bind_none, TreeCode.optional]
            exact .bindOption_none (by simpa [hchain', TreeCode.optional] using hchain)
          | some chain =>
            simp only [hchain', Option.bind_some]
            apply Eval.bindOption_some (by simpa [hchain', TreeCode.optional] using hchain)
            let pCode := TreeCode.list TreeCode.projection chain
            have ht5 := ht4.weaken pCode
            have hfold := Eval.invoke (program := program) (Eval.var (Fin.cases pCode env4) 0) (projectionChainProgram_executes chain)
            have hdomain := Eval.first (Eval.second (Eval.first (Eval.second ht5)))
            change Eval program _ _ (TreeCode.projection a) at hdomain
            by_cases he : MaskChain.projection chain = a
            · simp only [he, ↓reduceDIte]
              subst a
              apply Eval.guardEqual_accept hfold hdomain rfl
              have hbody := Eval.syntaxTag (k := 7) (Eval.node
                (Eval.second (Eval.second (Eval.first (Eval.second ht5))))
                (Eval.syntaxTag (k := 3) (Eval.node (Eval.second (Eval.second ht5))
                  (Eval.invoke (Eval.node (Eval.var _ 0) (Eval.var _ 4)) (programChainProgram_executes chain x)))))
              have hc := Eval.normalizationCall (hn4.weaken pCode) hbody (Eval.var _ 3) (Eval.var _ 1)
                (ih.single (.cut b (.app f (CutProgram.chain chain x))) xs child
                  (by have := hs; simp_all only [QuotedTree.node.sizeOf_spec]; omega))
              cases hc' : TreeCode.getNormalization (.cut b (.app f (CutProgram.chain chain x))) xs child with
              | none =>
                simp only [TreeCode.optional]
                exact .bindOption_none (by simpa [hc', TreeCode.optional] using hc)
              | some cert =>
                simp only [TreeCode.optional]
                apply Eval.bindOption_some (by simpa [hc', TreeCode.optional] using hc)
                exact .node (.leaf _) (.syntaxTag (.node (.var _ 1) (.var _ 0)))
            · simp only [he, ↓reduceDIte, TreeCode.optional]
              exact Eval.guardEqual_reject hfold hdomain (fun h => he (TreeCode.projection_injective h))

set_option linter.unusedSimpArgs false in
theorem normalIgnorePartial_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalIgnorePartial scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 11 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;> try (exact Eval.guardTag_reject (k := 7) ht (by rfl))
  case cut p f =>
    apply Eval.guardTag_accept ht (by rfl)
    cases input with
    | leaf => exact .branchLeaf hp (.leaf _)
    | node rawZeros child =>
      apply Eval.branchNode hp
      let env2 : Fin (m + 2) → QuotedTree := Fin.cases child (Fin.cases rawZeros env)
      have hn2 := hn.weaken2 rawZeros child
      have ht2 := ht.weaken2 rawZeros child
      have ha2 := ha.weaken2 rawZeros child
      have hz := Eval.invoke (Eval.node hn2 (Eval.var env2 1)) (programListParser_executes n rawZeros)
      cases hz' : TreeCode.getList (TreeCode.getProgram n) rawZeros with
      | none =>
        simp only [hz', Option.bind_none, TreeCode.optional]
        exact .bindOption_none (by simpa [hz', TreeCode.optional] using hz)
      | some zeros =>
        simp only [hz', Option.bind_some]
        apply Eval.bindOption_some (by simpa [hz', TreeCode.optional] using hz)
        let zCode := TreeCode.list TreeCode.program zeros
        let env3 : Fin (m + 2 + 1) → QuotedTree := Fin.cases zCode env2
        have ht3 := ht2.weaken zCode
        have hall := Eval.invoke (program := program) (Eval.var env3 0) (allZeroesProgram_executes zeros)
        have hlen := Eval.invoke (Eval.node (ha2.weaken zCode) (Eval.var env3 0))
          (lengthLEProgram_executes TreeCode.program TreeCode.program args zeros)
        have hmask := Eval.invoke (program := program) (Eval.invoke (Eval.var env3 0) (listLengthProgram_executes TreeCode.program zeros))
          (botMaskProgram_executes zeros.length)
        have happs := Eval.invoke (Eval.node (Eval.second (Eval.second ht3)) (Eval.var env3 0))
          (programAppsProgram_executes f zeros)
        have hc := Eval.normalizationCall (hn2.weaken zCode) happs (Eval.leaf env3) (Eval.var env3 1)
          (ih.single (f.apps zeros) [] child (by have := hs; simp_all only [QuotedTree.node.sizeOf_spec]; omega))
        have hcore := Eval.attachOption (k := 11) (Eval.var env3 0) hc
        have hrun := Eval.choose_bool hall (Eval.choose_bool hlen
          (Eval.guardEqual (Eval.first (Eval.second ht3)) hmask hcore) (Eval.leaf env3)) (Eval.leaf env3)
        convert hrun using 1 <;> try rfl
        dsimp only [env3, env2, zCode, TreeCode.program, TreeCode.tag, QuotedTree.first, QuotedTree.second]
        by_cases he : p = EtaProjection.botMask zeros.length
        · subst p
          by_cases hz0 : zeros.all CutProgram.isZero = true
          · by_cases hl : args.length ≤ zeros.length
            · cases hc' : TreeCode.getNormalization (f.apps zeros) [] child <;>
                simp [hz0, hl, hc', TreeCode.optional, TreeCode.normalization, TreeCode.attachOption]
            · simp [hz0, hl, TreeCode.optional]
          · simp [hz0, TreeCode.optional]
        · have heCode : TreeCode.projection p ≠ TreeCode.projection (.botMask zeros.length) :=
            fun h => he (TreeCode.projection_injective h)
          simp [he, heCode, TreeCode.optional]

set_option linter.unusedSimpArgs false in
theorem normalIgnoreFull_executes {program : TreeExpr 1} {m n bound : Nat} {env : Fin m → QuotedTree}
    {scope source pending proof : TreeExpr m} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree)
    (hn : Eval program env scope (TreeCode.nat n)) (ht : Eval program env source (TreeCode.program t))
    (ha : Eval program env pending (TreeCode.list TreeCode.program args)) (hp : Eval program env proof input)
    (ih : NormalizationBelow program bound) (hs : sizeOf input < bound) :
    Eval program env (normalIgnoreFull scope source pending proof)
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args (TreeCode.tag 12 input))) := by
  rw [TreeCode.getNormalization.eq_def]
  simp only [TreeCode.tag, TreeCode.getNat_nat]
  cases t <;> try (exact Eval.guardTag_reject (k := 7) ht (by rfl))
  case cut p f =>
    apply Eval.guardTag_accept ht (by rfl)
    cases input with
    | leaf => exact .choose_false hp (.leaf _)
    | node rawZeros tail =>
      apply Eval.choose_true hp
      cases tail with
      | leaf => exact .choose_false (.second hp) (.leaf _)
      | node rawFront proofTail =>
        apply Eval.choose_true (.second hp)
        cases proofTail with
        | leaf => exact .choose_false (.second (.second hp)) (.leaf _)
        | node rawRest child =>
          apply Eval.choose_true (.second (.second hp))
          have hz := Eval.invoke (Eval.node hn (Eval.first hp)) (programListParser_executes n rawZeros)
          cases hz' : TreeCode.getList (TreeCode.getProgram n) rawZeros with
          | none =>
            simp only [Option.bind_eq_bind, hz', Option.bind_none, TreeCode.optional]
            exact .bindOption_none (by simpa [hz', TreeCode.optional] using hz)
          | some zeros =>
            simp only [Option.bind_eq_bind, hz', Option.bind_some]
            apply Eval.bindOption_some (by simpa [hz', TreeCode.optional] using hz)
            let zCode := TreeCode.list TreeCode.program zeros
            have hf := Eval.invoke (Eval.node (hn.weaken zCode) ((Eval.first (Eval.second hp)).weaken zCode))
              (programListParser_executes n rawFront)
            cases hf' : TreeCode.getList (TreeCode.getProgram n) rawFront with
            | none =>
              simp only [hf', Option.bind_none, TreeCode.optional]
              exact .bindOption_none (by simpa [hf', TreeCode.optional] using hf)
            | some front =>
              simp only [hf', Option.bind_some]
              apply Eval.bindOption_some (by simpa [hf', TreeCode.optional] using hf)
              let fCode := TreeCode.list TreeCode.program front
              have hr := Eval.invoke (Eval.node ((hn.weaken zCode).weaken fCode)
                (((Eval.first (Eval.second (Eval.second hp))).weaken zCode).weaken fCode))
                (programListParser_executes n rawRest)
              cases hr' : TreeCode.getList (TreeCode.getProgram n) rawRest with
              | none =>
                simp only [hr', Option.bind_none, TreeCode.optional]
                exact .bindOption_none (by simpa [hr', TreeCode.optional] using hr)
              | some rest =>
                simp only [hr', Option.bind_some]
                apply Eval.bindOption_some (by simpa [hr', TreeCode.optional] using hr)
                let rCode := TreeCode.list TreeCode.program rest
                let env3 : Fin (m + 1 + 1 + 1) → QuotedTree := Fin.cases rCode (Fin.cases fCode (Fin.cases zCode env))
                have hn3 := ((hn.weaken zCode).weaken fCode).weaken rCode
                have ht3 := ((ht.weaken zCode).weaken fCode).weaken rCode
                have ha3 := ((ha.weaken zCode).weaken fCode).weaken rCode
                have hp3 := (((Eval.second (Eval.second (Eval.second hp))).weaken zCode).weaken fCode).weaken rCode
                have hall := Eval.invoke (program := program) (Eval.var env3 2) (allZeroesProgram_executes zeros)
                have hlen := Eval.invoke (program := program) (Eval.node (Eval.var env3 1) (Eval.var env3 2))
                  (lengthEQProgram_executes TreeCode.program TreeCode.program front zeros)
                have happend := Eval.invoke (program := program) (Eval.node (Eval.var env3 1) (Eval.var env3 0))
                  (listAppendProgram_executes TreeCode.program front rest)
                have hmask := Eval.invoke (program := program)
                  (Eval.invoke (Eval.var env3 2) (listLengthProgram_executes TreeCode.program zeros))
                  (botMaskProgram_executes zeros.length)
                have happs := Eval.invoke (Eval.node (Eval.second (Eval.second ht3)) (Eval.var env3 2))
                  (programAppsProgram_executes f zeros)
                have hc := Eval.normalizationCall hn3 happs (Eval.var env3 0) hp3
                  (ih.single (f.apps zeros) rest child (by have := hs; simp_all only [QuotedTree.node.sizeOf_spec]; omega))
                have hcore := Eval.attachTripleOption (k := 12) (Eval.var env3 2) (Eval.var env3 1) (Eval.var env3 0) hc
                have hrun := Eval.choose_bool hall (Eval.choose_bool hlen (Eval.guardEqual happend ha3
                  (Eval.guardEqual (Eval.first (Eval.second ht3)) hmask hcore)) (Eval.leaf env3)) (Eval.leaf env3)
                convert hrun using 1 <;> try rfl
                dsimp only [env3, zCode, fCode, rCode, TreeCode.program, TreeCode.tag, QuotedTree.first, QuotedTree.second]
                by_cases he : p = EtaProjection.botMask zeros.length
                · subst p
                  by_cases hz0 : zeros.all CutProgram.isZero = true
                  · by_cases hl : front.length = zeros.length
                    · by_cases haEq : front ++ rest = args
                      · subst args
                        cases hc' : TreeCode.getNormalization (f.apps zeros) rest child <;>
                          simp [hz0, hl, hc', TreeCode.optional, TreeCode.normalization, TreeCode.attachTripleOption]; rfl
                      · have haCode : TreeCode.list TreeCode.program (front ++ rest) ≠ TreeCode.list TreeCode.program args :=
                          fun h => haEq (TreeCode.list_injective TreeCode.program_injective h)
                        simp [hz0, hl, haEq, haCode, TreeCode.optional]
                    · simp [hz0, hl, TreeCode.optional]
                  · simp [hz0, TreeCode.optional]
                · have heCode : TreeCode.projection p ≠ TreeCode.projection (.botMask zeros.length) :=
                    fun h => he (TreeCode.projection_injective h)
                  simp [he, heCode, TreeCode.optional]

/-- Total validation is well founded in certificate size, independent of the
size of the indexed computation or its changing binding scope. -/
theorem normalizationParser_below (bound : Nat) : NormalizationBelow normalizationParser bound := by
  induction bound using Nat.strong_induction_on with
  | h bound ih =>
    constructor
    · intro n t args input hsmall
      have below := ih (sizeOf input) hsmall
      apply Eval.branchNode (.var _ _)
      apply Eval.branchLeaf (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      cases input with
      | leaf =>
        rw [TreeCode.getNormalization.eq_def]
        exact .branchLeaf (.var _ _) (.leaf _)
      | node key payload =>
        apply Eval.branchNode (.var _ _)
        have hs : sizeOf payload < sizeOf (QuotedTree.node key payload) := by
          simp only [QuotedTree.node.sizeOf_spec]; omega
        cases hk : TreeCode.getNat key with
        | none =>
          rw [TreeCode.getNormalization.eq_def]
          simp only [hk, TreeCode.optional]
          apply Eval.dispatch_none (.var _ _) _ (.leaf _)
          have hne : ∀ k, key ≠ TreeCode.nat k := by
            intro k he
            have := congrArg TreeCode.getNat he
            simp only [hk, TreeCode.getNat_nat, reduceCtorEq] at this
          change dispatchLookup key (normalizationClauses (.var 7) (.var 5) (.var 3) (.var 0)) = none
          simp [normalizationClauses, dispatchLookup, hne]
        | some k =>
          have he := TreeCode.getNat_code hk
          subst key
          cases k with
          | zero =>
            apply Eval.dispatch_lookup (.var _ _) (selected := normalBot (.var 5)) (by rfl)
            exact normalBot_executes t args payload (Eval.var _ _)
          | succ k =>
            cases k with
            | zero =>
              apply Eval.dispatch_lookup (.var _ _) (selected := normalTop (.var 5)) (by rfl)
              exact normalTop_executes t args payload (Eval.var _ _)
            | succ k =>
              cases k with
              | zero =>
                apply Eval.dispatch_lookup (.var _ _) (selected := normalVar (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                exact normalVar_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
              | succ k =>
                cases k with
                | zero =>
                  apply Eval.dispatch_lookup (.var _ _) (selected := normalApp (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                  exact normalApp_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
                | succ k =>
                  cases k with
                  | zero =>
                    apply Eval.dispatch_lookup (.var _ _) (selected := normalLam (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                    exact normalLam_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
                  | succ k =>
                    cases k with
                    | zero =>
                      apply Eval.dispatch_lookup (.var _ _) (selected := normalBeta (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                      exact normalBeta_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
                    | succ k =>
                      cases k with
                      | zero =>
                        apply Eval.dispatch_lookup (.var _ _) (selected := normalKon (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                        exact normalKon_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
                      | succ k =>
                        cases k with
                        | zero =>
                          apply Eval.dispatch_lookup (.var _ _) (selected := normalDrop (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                          exact normalDrop_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
                        | succ k =>
                          cases k with
                          | zero =>
                            apply Eval.dispatch_lookup (.var _ _) (selected := normalJoin (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                            exact normalJoin_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
                          | succ k =>
                            cases k with
                            | zero =>
                              apply Eval.dispatch_lookup (.var _ _) (selected := normalProject (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                              exact normalProject_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
                            | succ k =>
                              cases k with
                              | zero =>
                                apply Eval.dispatch_lookup (.var _ _) (selected := normalArrow (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                                exact normalArrow_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
                              | succ k =>
                                cases k with
                                | zero =>
                                  apply Eval.dispatch_lookup (.var _ _) (selected := normalIgnorePartial (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                                  exact normalIgnorePartial_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
                                | succ k =>
                                  cases k with
                                  | zero =>
                                    apply Eval.dispatch_lookup (.var _ _) (selected := normalIgnoreFull (.var 7) (.var 5) (.var 3) (.var 0)) (by rfl)
                                    exact normalIgnoreFull_executes t args payload (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) (Eval.var _ _) below hs
                                  | succ k =>
                                    rw [TreeCode.getNormalization.eq_def]
                                    simp only [TreeCode.getNat_nat, TreeCode.optional]
                                    exact Eval.dispatch_none (.var _ _) (by rfl) (.leaf _)
    · intro n args input hsmall
      have below := ih (sizeOf input) hsmall
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      cases input with
      | leaf =>
        apply Eval.branchLeaf (.var _ _)
        cases args with
        | nil =>
          rw [TreeCode.getNormalizations.eq_def]
          exact .branchLeaf (.var _ _) (.literal _ _)
        | cons t args =>
          rw [TreeCode.getNormalizations.eq_def]
          exact .branchNode (.var _ _) (.leaf _)
      | node child more =>
        apply Eval.branchNode (.var _ _)
        cases args with
        | nil =>
          rw [TreeCode.getNormalizations.eq_def]
          exact .branchLeaf (.var _ _) (.leaf _)
        | cons t args =>
          apply Eval.branchNode (.var _ _)
          have hchild := below.single t [] child (by simp only [QuotedTree.node.sizeOf_spec]; omega)
          have hmore := below.list args more (by simp only [QuotedTree.node.sizeOf_spec]; omega)
          have he : TreeCode.mergeOptionValues
              (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t [] child))
              (TreeCode.optional TreeCode.normalizations (TreeCode.getNormalizations args more)) =
              TreeCode.optional TreeCode.normalizations (TreeCode.getNormalizations (t :: args) (.node child more)) := by
            cases hc : TreeCode.getNormalization t [] child <;>
              cases hm : TreeCode.getNormalizations args more <;>
              simp [TreeCode.getNormalizations, hc, hm, TreeCode.optional,
                TreeCode.mergeOptionValues, TreeCode.normalizations]
          rw [← he]
          exact .pairOptionValues_raw
            (.normalizationCall (.var _ 7) (.var _ 1) (.leaf _) (.var _ 3) hchild)
            (.normalizationsCall (.var _ 7) (.var _ 0) (.var _ 2) hmore)


theorem normalizationParser_executes {n : Nat} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree) :
    Eval normalizationParser (fun _ => TreeCode.normalizationInput t args input) normalizationParser
      (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args input)) :=
  (normalizationParser_below (sizeOf input + 1)).single t args input (Nat.lt_succ_self _)

theorem normalizationsParser_executes {n : Nat} (args : List (CutProgram n)) (input : QuotedTree) :
    Eval normalizationParser (fun _ => TreeCode.normalizationsInput args input) normalizationParser
      (TreeCode.optional TreeCode.normalizations (TreeCode.getNormalizations args input)) :=
  (normalizationParser_below (sizeOf input + 1)).list args input (Nat.lt_succ_self _)

theorem normalizationParser_realizes {n : Nat} (t : CutProgram n) (args : List (CutProgram n)) (input : QuotedTree) :
    Observation.Behavior.app (Algebra.denote (Term.treeProgram normalizationParser))
      (Observation.Behavior.quoteTree (TreeCode.normalizationInput t args input)) =
      Observation.Behavior.quoteTree (TreeCode.optional TreeCode.normalization (TreeCode.getNormalization t args input)) :=
  realizes (normalizationParser_executes t args input)

end Hstar.TreeExpr
