module

public import Hstar.DecorationSubstitutionTreeProgram
public import Hstar.DecorationRootTreeProgram
public import Hstar.DecorationListOperationsTreeProgram
public import Hstar.IgnoredNormalTreePrograms
public import Hstar.NormalizationWork
public import Hstar.DecorationCompositionTreeProgram

/-! # Executing checked normalization certificates

Four modes normalize a certificate, normalize a list, branch over an outer
projection, and resume a projected work item. These concrete clauses are
paired below with exact execution proofs for every typed certificate and
all of its subsequent projection refinements.
-/

@[expose] public section

namespace Hstar.TreeCode

def normalizationExecutionInput {n : Nat} {t u : CutProgram n} {args rest : List (CutProgram n)}
    (h : CutNormalization t args) (d : CutDecoration t u) (ds : CutDecorations args rest) : QuotedTree :=
  .node (nat 0) (.node (executableNormalization h) (.node (executableDecoration d) (executableDecorations ds)))

def normalizationsExecutionInput {n : Nat} {args rest : List (CutProgram n)}
    (hs : CutNormalizations args) (ds : CutDecorations args rest) : QuotedTree :=
  .node (nat 1) (.node (executableNormalizations hs) (executableDecorations ds))

def projectedExecutionInput {n : Nat} (p : EtaProjection) (work : NormalizationWork n) : QuotedTree :=
  .node (nat 2) (.node (projection p) (normalizationWork work))

def resolvedExecutionInput {n : Nat} (work : NormalizationWork n) (a b : EtaProjection) : QuotedTree :=
  .node (nat 3) (.node (normalizationWork work) (.node (projection a) (projection b)))

end Hstar.TreeCode

namespace Hstar.TreeExpr

def normalizeCall {n : Nat} (h d ds : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 0)) (.node h (.node d ds)))

def normalizeListCall {n : Nat} (hs ds : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 1)) (.node hs ds))

def projectedCall {n : Nat} (p work : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 2)) (.node p work))

def resolvedCall {n : Nat} (work a b : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 3)) (.node work (.node a b)))

def decorateMask {n : Nat} (p d : TreeExpr n) : TreeExpr n := syntaxTag 8 (.node p d)

def normalCut {n : Nat} (p t : TreeExpr n) : TreeExpr n :=
  .invoke projectionNormalizerProgram (.node (.literal (TreeCode.nat 0)) (.node p t))

def normalizeVar {n : Nat} (payload p ds : TreeExpr n) : TreeExpr n :=
  .invoke projectionNormalizerProgram (.node (.literal (TreeCode.nat 1))
    (.node p (.node (left payload) (.node .leaf (normalizeListCall (right payload) ds)))))

def normalizeApp {n : Nat} (payload p native ds : TreeExpr n) : TreeExpr n :=
  normalizeCall payload
    (decorateMask (syntaxTag 3 (.node (.literal (TreeCode.projection .identity)) p)) (left (right native)))
    (.node (right (right native)) ds)

def normalizeBinder {n : Nat} (k : Nat) (payload p native : TreeExpr n) : TreeExpr n :=
  normalCut p (syntaxTag k (normalizeCall payload (right native) .leaf))

def normalizeBeta {n : Nat} (payload p native ds : TreeExpr n) : TreeExpr n :=
  projectedCall p (syntaxTag 0 (.node payload (.node (right native) (.node (left ds) (right ds)))))

def normalizeDrop {n : Nat} (payload p native ds : TreeExpr n) : TreeExpr n :=
  projectedCall p (syntaxTag 1 (.node payload (.node (right native) (right ds))))

def normalizeJoin {n : Nat} (payload p native ds : TreeExpr n) : TreeExpr n :=
  syntaxTag 2 (.node (normalizeCall (left payload) (decorateMask p (left (right native))) ds)
    (normalizeCall (right payload) (decorateMask p (right (right native))) ds))

def normalizeProject {n : Nat} (payload d ds : TreeExpr n) : TreeExpr n :=
  let tail := right (right payload)
  normalizeCall (left tail)
    (.invoke decorationCompositionProgram (.node (left (right tail)) d))
    (.invoke decorationsCompositionProgram (.node (right (right tail)) ds))

def normalizeArrow {n : Nat} (payload p native ds : TreeExpr n) : TreeExpr n :=
  projectedCall p (syntaxTag 2 (.node (right (right payload))
    (.node (left payload) (.node (left (right payload))
      (.node (right (right native)) (.node (left ds) (right ds)))))))

def normalizeIgnorePartial {n : Nat} (payload p native ds : TreeExpr n) : TreeExpr n :=
  let zeros := left payload
  let core := normalizeCall (right payload)
    (.invoke programAppsProgram (.node (right (right native)) zeros)) .leaf
  .invoke ignoredPrefixProgram (.node p (.node (.invoke listLengthProgram zeros)
    (.node (.invoke listLengthProgram ds) core)))

def normalizeIgnoreFull {n : Nat} (payload p native ds : TreeExpr n) : TreeExpr n :=
  let zeros := left payload
  let front := left (right payload)
  let h := right (right (right payload))
  let residual := .invoke projectionDropProgram (.node p (.invoke listLengthProgram zeros))
  let core := .invoke programAppsProgram (.node (right (right native)) zeros)
  normalizeCall h (decorateMask residual core)
    (.invoke listDropProgram (.node (.invoke listLengthProgram front) ds))

def normalizationExecutionDispatch : TreeExpr 4 :=
  let payload := right (left (.var 1))
  let p := left (.var 0)
  let native := right (.var 0)
  let d := left (right (.var 1))
  let ds := right (right (.var 1))
  dispatch (left (left (.var 1)))
    [(TreeCode.nat 0, .literal (TreeCode.bohm (.bot : Bohm 0))),
     (TreeCode.nat 1, choose (.invoke projectionTopFlagProgram p)
       (.literal (TreeCode.bohm (.top : Bohm 0))) (.literal (TreeCode.bohm (.bot : Bohm 0)))),
     (TreeCode.nat 2, normalizeVar payload p ds),
     (TreeCode.nat 3, normalizeApp payload p native ds),
     (TreeCode.nat 4, normalizeBinder 3 payload p native),
     (TreeCode.nat 5, normalizeBeta payload p native ds),
     (TreeCode.nat 6, normalizeBinder 4 payload p native),
     (TreeCode.nat 7, normalizeDrop payload p native ds),
     (TreeCode.nat 8, normalizeJoin payload p native ds),
     (TreeCode.nat 9, normalizeProject payload d ds),
     (TreeCode.nat 10, normalizeArrow payload p native ds),
     (TreeCode.nat 11, normalizeIgnorePartial payload p native ds),
     (TreeCode.nat 12, normalizeIgnoreFull payload p native ds)]

def normalizationExecutionMode : TreeExpr 3 :=
  .letE (.invoke decorationRootProgram (left (right (.var 0)))) normalizationExecutionDispatch

def normalizationsExecutionMode : TreeExpr 3 :=
  .branch (left (.var 0)) .leaf (.branch (right (.var 2)) .leaf
    (.node (normalizeCall (.var 3) (.var 1) .leaf) (normalizeListCall (.var 2) (.var 0))))

def projectedExecutionMode : TreeExpr 3 :=
  let p := left (.var 0)
  let work := right (.var 0)
  let a := left (right p)
  let b := right (right p)
  dispatch (left p)
    [(TreeCode.nat 0, .literal (TreeCode.bohm (.bot : Bohm 0))),
     (TreeCode.nat 1, resolvedCall work (.literal (TreeCode.projection .identity)) (.literal (TreeCode.projection .identity))),
     (TreeCode.nat 2, syntaxTag 2 (.node (projectedCall a work) (projectedCall b work))),
     (TreeCode.nat 3, resolvedCall work a b)]

def resolvedBeta {n : Nat} (payload a b : TreeExpr n) : TreeExpr n :=
  let tail := right payload
  normalizeCall (left payload)
    (decorateMask b (.invoke decorationSubstitutionProgram
      (.node (syntaxTag 0 (decorateMask a (left (right tail)))) (left tail)))) (right (right tail))

def resolvedDrop {n : Nat} (payload b : TreeExpr n) : TreeExpr n :=
  normalizeCall (left payload) (decorateMask b (left (right payload))) (right (right payload))

def resolvedArrow {n : Nat} (payload a b : TreeExpr n) : TreeExpr n :=
  let tail := right payload
  let codomainTail := right tail
  let functionTail := right codomainTail
  let argumentTail := right functionTail
  let chain := left tail
  let codomain := left codomainTail
  let df := left functionTail
  let dx := left argumentTail
  let ds := right argumentTail
  let arg := .invoke programChainProgram (.node chain (decorateMask a dx))
  normalizeCall (left payload) (decorateMask b (syntaxTag 7 (.node codomain (syntaxTag 3 (.node df arg))))) ds

def resolvedExecutionMode : TreeExpr 3 :=
  let work := left (.var 0)
  let a := left (right (.var 0))
  let b := right (right (.var 0))
  dispatch (left work)
    [(TreeCode.nat 0, resolvedBeta (right work) a b),
     (TreeCode.nat 1, resolvedDrop (right work) b),
     (TreeCode.nat 2, resolvedArrow (right work) a b)]

def normalizationExecutionProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, normalizationExecutionMode), (TreeCode.nat 1, normalizationsExecutionMode),
     (TreeCode.nat 2, projectedExecutionMode), (TreeCode.nat 3, resolvedExecutionMode)])

theorem Eval.decorateMask {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {projection body : TreeExpr m} {p : EtaProjection} {t u : CutProgram n} {d : CutDecoration t u}
    (hp : Eval program env projection (TreeCode.projection p))
    (hd : Eval program env body (TreeCode.executableDecoration d)) :
    Eval program env (TreeExpr.decorateMask projection body) (TreeCode.executableDecoration (.mask p d)) :=
  .syntaxTag (.node hp hd)

theorem Eval.normalCut {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {projection body : TreeExpr m} {p : EtaProjection} {t : Bohm n}
    (hp : Eval program env projection (TreeCode.projection p)) (ht : Eval program env body (TreeCode.bohm t)) :
    Eval program env (TreeExpr.normalCut projection body) (TreeCode.bohm (p.normalizer.cut t)) :=
  .invoke (.node (.literal _ _) (.node hp ht)) (projectionCutProgram_executes p t)

theorem Eval.normalizeCall {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {certificate body arguments : TreeExpr m} {t u : CutProgram n} {args rest : List (CutProgram n)}
    {h : CutNormalization t args} {d : CutDecoration t u} {ds : CutDecorations args rest} {value : QuotedTree}
    (hh : Eval program env certificate (TreeCode.executableNormalization h))
    (hd : Eval program env body (TreeCode.executableDecoration d))
    (hs : Eval program env arguments (TreeCode.executableDecorations ds))
    (he : Eval program (fun _ => TreeCode.normalizationExecutionInput h d ds) program value) :
    Eval program env (TreeExpr.normalizeCall certificate body arguments) value :=
  .recur (.node (.literal _ _) (.node hh (.node hd hs))) he

theorem Eval.normalizeListCall {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {certificates arguments : TreeExpr m} {args rest : List (CutProgram n)}
    {hs : CutNormalizations args} {ds : CutDecorations args rest} {value : QuotedTree}
    (hh : Eval program env certificates (TreeCode.executableNormalizations hs))
    (hd : Eval program env arguments (TreeCode.executableDecorations ds))
    (he : Eval program (fun _ => TreeCode.normalizationsExecutionInput hs ds) program value) :
    Eval program env (TreeExpr.normalizeListCall certificates arguments) value :=
  .recur (.node (.literal _ _) (.node hh hd)) he

theorem Eval.projectedCall {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {projection payload : TreeExpr m} {p : EtaProjection} {work : NormalizationWork n} {value : QuotedTree}
    (hp : Eval program env projection (TreeCode.projection p)) (hw : Eval program env payload (TreeCode.normalizationWork work))
    (he : Eval program (fun _ => TreeCode.projectedExecutionInput p work) program value) :
    Eval program env (TreeExpr.projectedCall projection payload) value :=
  .recur (.node (.literal _ _) (.node hp hw)) he

theorem Eval.resolvedCall {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {payload domain codomain : TreeExpr m} {a b : EtaProjection} {work : NormalizationWork n} {value : QuotedTree}
    (hw : Eval program env payload (TreeCode.normalizationWork work))
    (ha : Eval program env domain (TreeCode.projection a)) (hb : Eval program env codomain (TreeCode.projection b))
    (he : Eval program (fun _ => TreeCode.resolvedExecutionInput work a b) program value) :
    Eval program env (TreeExpr.resolvedCall payload domain codomain) value :=
  .recur (.node (.literal _ _) (.node hw (.node ha hb))) he

theorem Eval.decorationApp {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {head argument : TreeExpr m} {f g x y : CutProgram n} {df : CutDecoration f g} {dx : CutDecoration x y}
    (hf : Eval program env head (TreeCode.executableDecoration df))
    (hx : Eval program env argument (TreeCode.executableDecoration dx)) :
    Eval program env (TreeExpr.syntaxTag 3 (.node head argument)) (TreeCode.executableDecoration (.app df dx)) :=
  .syntaxTag (.node hf hx)

theorem Eval.decorationCut {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {projection body : TreeExpr m} {p : EtaProjection} {t u : CutProgram n} {d : CutDecoration t u}
    (hp : Eval program env projection (TreeCode.projection p))
    (hd : Eval program env body (TreeCode.executableDecoration d)) :
    Eval program env (TreeExpr.syntaxTag 7 (.node projection body)) (TreeCode.executableDecoration (.cut p d)) :=
  .syntaxTag (.node hp hd)

theorem Eval.decorationCons {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {head tail : TreeExpr m} {t u : CutProgram n} {args rest : List (CutProgram n)}
    {d : CutDecoration t u} {ds : CutDecorations args rest}
    (hd : Eval program env head (TreeCode.executableDecoration d))
    (hs : Eval program env tail (TreeCode.executableDecorations ds)) :
    Eval program env (.node head tail) (TreeCode.executableDecorations (.cons d ds)) := .node hd hs

theorem Eval.bohmLam {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {body : TreeExpr m} {b : Bohm (n + 1)} (hb : Eval program env body (TreeCode.bohm b)) :
    Eval program env (TreeExpr.syntaxTag 3 body) (TreeCode.bohm (.lam b)) := .syntaxTag hb

theorem Eval.bohmKon {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {body : TreeExpr m} {b : Bohm n} (hb : Eval program env body (TreeCode.bohm b)) :
    Eval program env (TreeExpr.syntaxTag 4 body) (TreeCode.bohm (.kon b)) := .syntaxTag hb

theorem normalizationExecutionStep {n : Nat} {t u : CutProgram n} {args rest : List (CutProgram n)}
    (h : CutNormalization t args) (d : CutDecoration t u) (ds : CutDecorations args rest) {root value : QuotedTree}
    (hr : Eval decorationRootProgram (fun _ => TreeCode.executableDecoration d) decorationRootProgram root)
    (hc : Eval normalizationExecutionProgram (Fin.cases root (TreeCode.projectionStateEnv 0
      (.node (TreeCode.executableNormalization h) (.node (TreeCode.executableDecoration d) (TreeCode.executableDecorations ds)))))
      normalizationExecutionDispatch value) :
    Eval normalizationExecutionProgram (fun _ => TreeCode.normalizationExecutionInput h d ds) normalizationExecutionProgram value := by
  apply Eval.branchNode (.var _ _)
  apply Eval.dispatch_lookup (.var _ _) (by rfl)
  exact .letE (.invoke (.first (.second (.var _ 0))) hr) hc

def NormalizesCertificate {n : Nat} {t : CutProgram n} {args : List (CutProgram n)} (h : CutNormalization t args) : Prop :=
  ∀ {u : CutProgram n} {rest : List (CutProgram n)} (d : CutDecoration t u) (ds : CutDecorations args rest),
    Eval normalizationExecutionProgram (fun _ => TreeCode.normalizationExecutionInput h d ds) normalizationExecutionProgram
      (TreeCode.bohm (h.decorate u rest d ds).tree)

def NormalizesCertificates {n : Nat} {args : List (CutProgram n)} (hs : CutNormalizations args) : Prop :=
  ∀ {rest : List (CutProgram n)} (ds : CutDecorations args rest),
    Eval normalizationExecutionProgram (fun _ => TreeCode.normalizationsExecutionInput hs ds) normalizationExecutionProgram
      (TreeCode.bohmArgs (hs.decorate rest ds).trees)

def WorkCertificateExec {n : Nat} : NormalizationWork n → Prop
  | .beta h _ _ _ => NormalizesCertificate h
  | .drop h _ _ => NormalizesCertificate h
  | .arrow _ _ h _ _ _ => NormalizesCertificate h

theorem normalizationResolvedProgram_executes {n : Nat} (work : NormalizationWork n)
    (h : WorkCertificateExec work) (a b : EtaProjection) :
    Eval normalizationExecutionProgram (fun _ => TreeCode.resolvedExecutionInput work a b) normalizationExecutionProgram
      (TreeCode.bohm (work.resolveTree a b)) := by
  cases work with
  | beta hcert db dx ds =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
    let env := TreeCode.projectionStateEnv 3
      (.node (TreeCode.normalizationWork (.beta hcert db dx ds)) (.node (TreeCode.projection a) (TreeCode.projection b)))
    have ha := Eval.first (program := normalizationExecutionProgram) (Eval.second (Eval.var env 0))
    have hb := Eval.second (program := normalizationExecutionProgram) (Eval.second (Eval.var env 0))
    have hd := Eval.first (program := normalizationExecutionProgram) (Eval.second (Eval.second (Eval.first (Eval.var env 0))))
    have hx := Eval.first (program := normalizationExecutionProgram)
      (Eval.second (Eval.second (Eval.second (Eval.first (Eval.var env 0)))))
    have harg := Eval.decorateMask ha hx
    have hsub := Eval.invoke (Eval.node (Eval.syntaxTag (k := 0) harg) hd)
      (decorationBetaProgram_executes db (.mask a dx))
    exact .normalizeCall (.first (.second (.first (.var _ 0)))) (.decorateMask hb hsub)
      (.second (.second (.second (.second (.first (.var _ 0)))))) (h (.mask b (db.substZero (.mask a dx))) ds)
  | drop hcert db ds =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
    exact .normalizeCall (.first (.second (.first (.var _ 0))))
      (.decorateMask (.second (.second (.var _ 0))) (.first (.second (.second (.first (.var _ 0))))))
      (.second (.second (.second (.first (.var _ 0))))) (h (.mask b db) ds)
  | arrow chain codomain hcert df dx ds =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
    let env := TreeCode.projectionStateEnv 3
      (.node (TreeCode.normalizationWork (.arrow chain codomain hcert df dx ds))
        (.node (TreeCode.projection a) (TreeCode.projection b)))
    have ha := Eval.first (program := normalizationExecutionProgram) (Eval.second (Eval.var env 0))
    have hb := Eval.second (program := normalizationExecutionProgram) (Eval.second (Eval.var env 0))
    have hw := Eval.second (program := normalizationExecutionProgram) (Eval.first (Eval.var env 0))
    have htail := Eval.second hw
    have hbTail := Eval.second htail
    have hfTail := Eval.second hbTail
    have hxTail := Eval.second hfTail
    have harg := Eval.decorateMask ha (Eval.first hxTail)
    have hchain := Eval.invoke (Eval.node (Eval.first htail) harg) (decorationChainProgram_executes chain (.mask a dx))
    have hbody := Eval.decorateMask (d := CutDecoration.cut codomain (.app df (CutDecoration.chain chain (.mask a dx))))
      hb (Eval.syntaxTag (k := 7) (Eval.node (Eval.first hbTail)
      (Eval.syntaxTag (k := 3) (Eval.node (Eval.first hfTail) hchain))))
    exact .normalizeCall (.first hw) hbody (.second hxTail)
      (h (.mask b (.cut codomain (.app df (CutDecoration.chain chain (.mask a dx))))) ds)

theorem normalizationProjectedProgram_executes {n : Nat} (work : NormalizationWork n)
    (h : ∀ a b, Eval normalizationExecutionProgram (fun _ => TreeCode.resolvedExecutionInput work a b)
      normalizationExecutionProgram (TreeCode.bohm (work.resolveTree a b))) (p : EtaProjection) :
    Eval normalizationExecutionProgram (fun _ => TreeCode.projectedExecutionInput p work) normalizationExecutionProgram
      (TreeCode.bohm (projectedNormalTree p work.resolveTree)) := by
  induction p with
  | bot =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl) (.literal _ _)
  | identity =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
    exact .resolvedCall (.second (.var _ 0)) (.literal _ _) (.literal _ _) (h .identity .identity)
  | join a b ha hb =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
    exact .syntaxTag (.node
      (.projectedCall (.first (.second (.first (.var _ 0)))) (.second (.var _ 0)) ha)
      (.projectedCall (.second (.second (.first (.var _ 0)))) (.second (.var _ 0)) hb))
  | arrow a b =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
    exact .resolvedCall (.second (.var _ 0)) (.first (.second (.first (.var _ 0))))
      (.second (.second (.first (.var _ 0)))) (h a b)

theorem normalizationBot_tree {n : Nat} {args : List (CutProgram n)} {u : CutProgram n} {rest : List (CutProgram n)}
    (d : CutDecoration (.bot : CutProgram n) u) (ds : CutDecorations args rest) :
    (CutNormalization.decorate (.bot args) u rest d ds).tree = .bot := by
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn
    unfold CutNormalization.decorate
    rw [hr]
    rfl

theorem normalizationBot_executes {n : Nat} (args : List (CutProgram n)) : NormalizesCertificate (.bot args) := by
  intro u rest d ds
  rw [normalizationBot_tree]
  apply normalizationExecutionStep _ _ _ (decorationRootProgram_executes d)
  exact Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl) (.literal _ _)

theorem normalizationTop_executes {n : Nat} (args : List (CutProgram n)) : NormalizesCertificate (.top args) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn
    have hroot := decorationRootProgram_executes d
    unfold TreeCode.executableDecorationRoot at hroot
    rw [hr] at hroot
    unfold CutNormalization.decorate
    rw [hr]
    dsimp only []
    by_cases ht : p.topFlag = true
    · simp only [ht, ↓reduceDIte]
      apply normalizationExecutionStep _ _ _ hroot
      apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
      have hf := projectionTopFlagProgram_executes p
      rw [ht] at hf
      exact .choose_true (.invoke (.first (.var _ 0)) hf) (.literal _ _)
    · simp only [ht]
      apply normalizationExecutionStep _ _ _ hroot
      apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
      have hf := projectionTopFlagProgram_executes p
      have ht' : p.topFlag = false := by cases h : p.topFlag <;> simp_all
      rw [ht'] at hf
      exact .choose_false (.invoke (.first (.var _ 0)) hf) (.literal _ _)

theorem normalizationVar_executes {n : Nat} (v : Fin n) {args : List (CutProgram n)}
    (hs : CutNormalizations args) (ih : NormalizesCertificates hs) : NormalizesCertificate (.var v hs) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn
    have hroot := decorationRootProgram_executes d
    unfold TreeCode.executableDecorationRoot at hroot
    rw [hr] at hroot
    unfold CutNormalization.decorate
    rw [hr]
    dsimp only []
    apply normalizationExecutionStep _ _ _ hroot
    apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
    exact .invoke (.node (.literal _ _) (.node (.first (.var _ 0))
      (.node (.first (.second (.first (.var _ 1)))) (.node (.leaf _)
        (.normalizeListCall (.second (.second (.first (.var _ 1)))) (.second (.second (.var _ 1))) (ih ds))))))
      (projectionSpineProgram_executes p v .nil (hs.decorate rest ds).trees)

theorem normalizationApp_executes {n : Nat} {f x : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization f (x :: args)) (ih : NormalizesCertificate h) : NormalizesCertificate (.app h) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn with
    | app df dx =>
      have hroot := decorationRootProgram_executes d
      unfold TreeCode.executableDecorationRoot at hroot
      rw [hr] at hroot
      unfold CutNormalization.decorate
      rw [hr]
      dsimp only []
      apply normalizationExecutionStep _ _ _ hroot
      apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
      exact .normalizeCall (.second (.first (.var _ 1)))
        (.decorateMask (p := .arrow .identity p) (.syntaxTag (.node (.literal _ _) (.first (.var _ 0))))
          (.first (.second (.second (.var _ 0)))))
        (.decorationCons (.second (.second (.second (.var _ 0)))) (.second (.second (.var _ 1))))
        (ih (.mask (.arrow .identity p) df) (.cons dx ds))

theorem normalizationLam_executes {n : Nat} {body : CutProgram (n + 1)}
    (h : CutNormalization body []) (ih : NormalizesCertificate h) : NormalizesCertificate (.lam h) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn with
    | lam db =>
      cases ds with
      | nil =>
        have hroot := decorationRootProgram_executes d
        unfold TreeCode.executableDecorationRoot at hroot
        rw [hr] at hroot
        unfold CutNormalization.decorate
        rw [hr]
        dsimp only []
        apply normalizationExecutionStep _ _ _ hroot
        apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
        exact .normalCut (.first (.var _ 0)) (.bohmLam
          (.normalizeCall (.second (.first (.var _ 1))) (.second (.second (.var _ 0))) (.leaf _) (ih db .nil)))

theorem normalizationKon_executes {n : Nat} {body : CutProgram n}
    (h : CutNormalization body []) (ih : NormalizesCertificate h) : NormalizesCertificate (.kon h) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn with
    | kon db =>
      cases ds with
      | nil =>
        have hroot := decorationRootProgram_executes d
        unfold TreeCode.executableDecorationRoot at hroot
        rw [hr] at hroot
        unfold CutNormalization.decorate
        rw [hr]
        dsimp only []
        apply normalizationExecutionStep _ _ _ hroot
        apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
        exact .normalCut (.first (.var _ 0)) (.bohmKon
          (.normalizeCall (.second (.first (.var _ 1))) (.second (.second (.var _ 0))) (.leaf _) (ih db .nil)))

theorem normalizationBeta_executes {n : Nat} {body : CutProgram (n + 1)} {x : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization (body.substZero x) args) (ih : NormalizesCertificate h) : NormalizesCertificate (.beta h) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn with
    | lam db =>
      cases ds with
      | cons dx dr =>
        have hroot := decorationRootProgram_executes d
        unfold TreeCode.executableDecorationRoot at hroot
        rw [hr] at hroot
        unfold CutNormalization.decorate
        rw [hr]
        dsimp only [CutProgram.lam.noConfusion, CutProgram.noConfusion, List.cons.noConfusion, List.noConfusion, NormalValue.cast, id]
        rw [NormalValue.projectedApplication_tree]
        apply normalizationExecutionStep _ _ _ hroot
        apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
        exact .projectedCall (work := .beta h db dx dr) (.first (.var _ 0))
          (.syntaxTag (.node (.second (.first (.var _ 1))) (.node (.second (.second (.var _ 0)))
            (.node (.first (.second (.second (.var _ 1)))) (.second (.second (.second (.var _ 1))))))))
          (normalizationProjectedProgram_executes (.beta h db dx dr)
            (normalizationResolvedProgram_executes _ ih) p)

theorem normalizationDrop_executes {n : Nat} {body x : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization body args) (ih : NormalizesCertificate h) :
    NormalizesCertificate (CutNormalization.drop (x := x) h) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn with
    | kon db =>
      cases ds with
      | cons dx dr =>
        have hroot := decorationRootProgram_executes d
        unfold TreeCode.executableDecorationRoot at hroot
        rw [hr] at hroot
        unfold CutNormalization.decorate
        rw [hr]
        dsimp only [CutProgram.kon.noConfusion, CutProgram.noConfusion, List.cons.noConfusion, List.noConfusion, NormalValue.cast, id]
        rw [NormalValue.projectedApplication_tree]
        apply normalizationExecutionStep _ _ _ hroot
        apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
        exact .projectedCall (work := .drop h db dr) (.first (.var _ 0))
          (.syntaxTag (.node (.second (.first (.var _ 1))) (.node (.second (.second (.var _ 0)))
            (.second (.second (.second (.var _ 1)))))))
          (normalizationProjectedProgram_executes (.drop h db dr)
            (normalizationResolvedProgram_executes _ ih) p)

theorem normalizationJoin_executes {n : Nat} {f g : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization f args) (k : CutNormalization g args)
    (ih : NormalizesCertificate h) (ik : NormalizesCertificate k) : NormalizesCertificate (.join h k) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn with
    | join df dg =>
      have hroot := decorationRootProgram_executes d
      unfold TreeCode.executableDecorationRoot at hroot
      rw [hr] at hroot
      unfold CutNormalization.decorate
      rw [hr]
      dsimp only []
      apply normalizationExecutionStep _ _ _ hroot
      apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
      exact .syntaxTag (.node
        (.normalizeCall (.first (.second (.first (.var _ 1))))
          (.decorateMask (.first (.var _ 0)) (.first (.second (.second (.var _ 0)))))
          (.second (.second (.var _ 1))) (ih (.mask p df) ds))
        (.normalizeCall (.second (.second (.first (.var _ 1))))
          (.decorateMask (.first (.var _ 0)) (.second (.second (.second (.var _ 0)))))
          (.second (.second (.var _ 1))) (ik (.mask p dg) ds)))

theorem normalizationProject_executes {n : Nat} {t u : CutProgram n} {args rest : List (CutProgram n)}
    (h : CutNormalization t args) (d0 : CutDecoration t u) (ds0 : CutDecorations args rest)
    (ih : NormalizesCertificate h) : NormalizesCertificate (.project h d0 ds0) := by
  intro target pending d ds
  unfold CutNormalization.decorate
  apply normalizationExecutionStep _ _ _ (decorationRootProgram_executes d)
  apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
  exact .normalizeCall (.first (.second (.second (.second (.first (.var _ 1))))))
    (.invoke (.node (.first (.second (.second (.second (.second (.first (.var _ 1))))))) (.first (.second (.var _ 1))))
      (decorationCompositionProgram_executes d d0))
    (.invoke (.node (.second (.second (.second (.second (.second (.first (.var _ 1))))))) (.second (.second (.var _ 1))))
      (decorationsCompositionProgram_executes ds ds0)) (ih (d0.trans d) (ds0.trans ds))

theorem normalizationArrow_executes {n : Nat} (chain : List EtaProjection) (codomain : EtaProjection)
    {f x : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization (.cut codomain (.app f (CutProgram.chain chain x))) args) (ih : NormalizesCertificate h) :
    NormalizesCertificate (.arrowApply chain codomain h) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn with
    | cut _ df =>
      cases ds with
      | cons dx dr =>
        have hroot := decorationRootProgram_executes d
        unfold TreeCode.executableDecorationRoot at hroot
        rw [hr] at hroot
        unfold CutNormalization.decorate
        rw [hr]
        dsimp only [CutProgram.cut.noConfusion, CutProgram.noConfusion, List.cons.noConfusion, List.noConfusion, NormalValue.cast, id]
        rw [NormalValue.projectedApplication_tree]
        apply normalizationExecutionStep _ _ _ hroot
        apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
        refine Eval.projectedCall (work := .arrow chain codomain h df dx dr) (.first (.var _ 0)) ?_
          (normalizationProjectedProgram_executes (.arrow chain codomain h df dx dr)
            (normalizationResolvedProgram_executes _ ih) p)
        apply Eval.syntaxTag
        refine .node (.second (.second (.second (.first (.var _ 1))))) ?_
        refine .node (.first (.second (.first (.var _ 1)))) ?_
        refine .node (.first (.second (.second (.first (.var _ 1))))) ?_
        exact .node (.second (.second (.second (.var _ 0))))
          (.node (.first (.second (.second (.var _ 1)))) (.second (.second (.second (.var _ 1)))) )

theorem normalizationIgnorePartial_executes {n : Nat} (zs : List (CutProgram n))
    (hz : ∀ z ∈ zs, z.isZero = true) {f : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization (f.apps zs) []) (hargs : args.length ≤ zs.length) (ih : NormalizesCertificate h) :
    NormalizesCertificate (.ignorePartial zs hz h hargs) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn with
    | cut _ df =>
      have hroot := decorationRootProgram_executes d
      unfold TreeCode.executableDecorationRoot at hroot
      rw [hr] at hroot
      unfold CutNormalization.decorate
      rw [hr]
      dsimp only [CutProgram.cut.noConfusion, CutProgram.noConfusion, id]
      apply normalizationExecutionStep _ _ _ hroot
      apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
      have ha := decorationAppsProgram_executes (CutDecorations.refl zs) df
      rw [TreeCode.executableDecorations_refl] at ha
      apply Eval.invoke _ (ignoredPrefixProgram_executes p zs.length rest.length
        (h.decorate _ [] (df.apps (CutDecorations.refl zs)) .nil).tree)
      refine .node (.first (.var _ 0)) (.node ?_ (.node ?_ ?_))
      · exact .invoke (.first (.second (.first (.var _ 1)))) (listLengthProgram_executes TreeCode.program zs)
      · exact .invoke (.second (.second (.var _ 1))) (decorationsLengthProgram_executes ds)
      · refine .normalizeCall (.second (.second (.first (.var _ 1)))) ?_ (.leaf _)
          (ih (df.apps (CutDecorations.refl zs)) .nil)
        apply Eval.invoke _ ha
        exact .node (.second (.second (.second (.var _ 0)))) (.first (.second (.first (.var _ 1))))

theorem normalizationIgnoreFull_executes {n : Nat} (zs front : List (CutProgram n))
    (hz : ∀ z ∈ zs, z.isZero = true) (hlen : front.length = zs.length)
    {f : CutProgram n} {args : List (CutProgram n)} (h : CutNormalization (f.apps zs) args)
    (ih : NormalizesCertificate h) : NormalizesCertificate (.ignoreFull zs front hz hlen h) := by
  intro u rest d ds
  cases hr : d.root with
  | mk core p dn hp =>
    cases dn with
    | cut _ df =>
      have hroot := decorationRootProgram_executes d
      unfold TreeCode.executableDecorationRoot at hroot
      rw [hr] at hroot
      have ha := decorationAppsProgram_executes (CutDecorations.refl zs) df
      rw [TreeCode.executableDecorations_refl] at ha
      have hd := decorationsDropProgram_executes front args ds
      cases hsplit : ds.split front args with
      | mk front' back' he dl dr =>
        cases he
        rw [hsplit] at hd
        unfold CutNormalization.decorate
        rw [hr]
        dsimp only [CutProgram.cut.noConfusion, CutProgram.noConfusion, id]
        rw [hsplit]
        dsimp only []
        apply normalizationExecutionStep _ _ _ hroot
        apply Eval.dispatch_lookup (.first (.first (.var _ 1))) (by rfl)
        refine .normalizeCall (.second (.second (.second (.second (.first (.var _ 1))))))
          (.decorateMask ?_ ?_) ?_ (ih (.mask (p.drop zs.length) (df.apps (CutDecorations.refl zs))) dr)
        · apply Eval.invoke _ (projectionDropProgram_executes p zs.length)
          exact .node (.first (.var _ 0))
            (.invoke (.first (.second (.first (.var _ 1)))) (listLengthProgram_executes TreeCode.program zs))
        · apply Eval.invoke _ ha
          exact .node (.second (.second (.second (.var _ 0)))) (.first (.second (.first (.var _ 1))))
        · apply Eval.invoke _ hd
          exact .node (.invoke (.first (.second (.second (.first (.var _ 1)))))
            (listLengthProgram_executes TreeCode.program front)) (.second (.second (.var _ 1)))

theorem normalizationsNil_executes {n : Nat} : NormalizesCertificates (CutNormalizations.nil (n := n)) := by
  intro rest ds
  cases ds with
  | nil => exact .branchNode (.var _ _) (Eval.dispatch_lookup (.var _ _) (by rfl)
      (.branchLeaf (.first (.var _ _)) (.leaf _)))

theorem normalizationsCons_executes {n : Nat} {t : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization t []) (hs : CutNormalizations args)
    (ih : NormalizesCertificate h) (ihs : NormalizesCertificates hs) : NormalizesCertificates (.cons h hs) := by
  intro rest ds
  cases ds with
  | cons d ds =>
    unfold CutNormalizations.decorate
    dsimp only [List.cons.noConfusion, List.noConfusion, id]
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.branchNode (.first (.var _ 0))
    apply Eval.branchNode (.second (.var _ 2))
    exact .node (.normalizeCall (.var _ 3) (.var _ 1) (.leaf _) (ih d .nil))
      (.normalizeListCall (.var _ 2) (.var _ 0) (ihs ds))

mutual

theorem normalizationExecutionProgram_executes {n : Nat} {t : CutProgram n} {args : List (CutProgram n)}
    (h : CutNormalization t args) : NormalizesCertificate h :=
  match h with
  | .bot args => normalizationBot_executes args
  | .top args => normalizationTop_executes args
  | .var v hs => normalizationVar_executes v hs (normalizationsExecutionProgram_executes hs)
  | .app h => normalizationApp_executes h (normalizationExecutionProgram_executes h)
  | .lam h => normalizationLam_executes h (normalizationExecutionProgram_executes h)
  | .beta h => normalizationBeta_executes h (normalizationExecutionProgram_executes h)
  | .kon h => normalizationKon_executes h (normalizationExecutionProgram_executes h)
  | .drop h => normalizationDrop_executes h (normalizationExecutionProgram_executes h)
  | .join h k => normalizationJoin_executes h k (normalizationExecutionProgram_executes h) (normalizationExecutionProgram_executes k)
  | .project h d ds => normalizationProject_executes h d ds (normalizationExecutionProgram_executes h)
  | .arrowApply chain codomain h => normalizationArrow_executes chain codomain h (normalizationExecutionProgram_executes h)
  | .ignorePartial zs hz h hargs => normalizationIgnorePartial_executes zs hz h hargs (normalizationExecutionProgram_executes h)
  | .ignoreFull zs front hz hlen h => normalizationIgnoreFull_executes zs front hz hlen h (normalizationExecutionProgram_executes h)

theorem normalizationsExecutionProgram_executes {n : Nat} {args : List (CutProgram n)}
    (hs : CutNormalizations args) : NormalizesCertificates hs :=
  match hs with
  | .nil => normalizationsNil_executes
  | .cons h hs => normalizationsCons_executes h hs (normalizationExecutionProgram_executes h) (normalizationsExecutionProgram_executes hs)

end

theorem normalizationProgram_executes {n : Nat} {t : CutProgram n} (h : CutNormalization t []) :
    Eval normalizationExecutionProgram (fun _ => .node (TreeCode.nat 0)
      (.node (TreeCode.executableNormalization h) (.node (TreeCode.program t) .leaf))) normalizationExecutionProgram
      (TreeCode.bohm h.normalize.tree) := by
  have he := normalizationExecutionProgram_executes h (CutDecoration.refl t) CutDecorations.nil
  simpa only [TreeCode.normalizationExecutionInput, TreeCode.executableDecoration_refl,
    TreeCode.executableDecorations, CutNormalization.normalize, CutDecorations.refl] using he

end Hstar.TreeExpr
