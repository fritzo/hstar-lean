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
finite syntax and side-condition checks. The complete execution/equivalence
proof is an outstanding obligation; these definitions alone do not prove
realizability of the pair checker or definability of A.
-/

@[expose] public section

namespace Hstar.TreeCode

def normalizationInput {n : Nat} (t : CutProgram n) (args : List (CutProgram n)) (proof : QuotedTree) : QuotedTree :=
  .node .leaf (.node (nat n) (.node (program t) (.node (list program args) proof)))

def normalizationsInput {n : Nat} (args : List (CutProgram n)) (proof : QuotedTree) : QuotedTree :=
  .node (.node .leaf .leaf) (.node (nat n) (.node (list program args) proof))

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

end Hstar.TreeExpr
