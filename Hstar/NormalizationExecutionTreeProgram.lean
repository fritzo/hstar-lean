module

public import Hstar.DecorationSubstitutionTreeProgram
public import Hstar.DecorationRootTreeProgram
public import Hstar.DecorationListOperationsTreeProgram
public import Hstar.IgnoredNormalTreePrograms
public import Hstar.NormalizationWork

/-! # Executing checked normalization certificates

Four modes normalize a certificate, normalize a list, branch over an outer
projection, and resume a projected work item. These concrete clauses are
paired below with execution proofs; until those are complete, this module
does not establish realizability of the final admission test.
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

def normalizationExecutionMode : TreeExpr 3 :=
  let h := left (.var 0)
  let d := left (right (.var 0))
  let ds := right (right (.var 0))
  .letE (.invoke decorationRootProgram d)
    (let payload := right h.weaken
     let p := left (.var 0)
     let native := right (.var 0)
     dispatch (left h.weaken)
       [(TreeCode.nat 0, .literal (TreeCode.bohm (.bot : Bohm 0))),
        (TreeCode.nat 1, choose (.invoke projectionTopFlagProgram p)
          (.literal (TreeCode.bohm (.top : Bohm 0))) (.literal (TreeCode.bohm (.bot : Bohm 0)))),
        (TreeCode.nat 2, normalizeVar payload p ds.weaken),
        (TreeCode.nat 3, normalizeApp payload p native ds.weaken),
        (TreeCode.nat 4, normalizeBinder 3 payload p native),
        (TreeCode.nat 5, normalizeBeta payload p native ds.weaken),
        (TreeCode.nat 6, normalizeBinder 4 payload p native),
        (TreeCode.nat 7, normalizeDrop payload p native ds.weaken),
        (TreeCode.nat 8, normalizeJoin payload p native ds.weaken),
        (TreeCode.nat 9, normalizeProject payload d.weaken ds.weaken),
        (TreeCode.nat 10, normalizeArrow payload p native ds.weaken),
        (TreeCode.nat 11, normalizeIgnorePartial payload p native ds.weaken),
        (TreeCode.nat 12, normalizeIgnoreFull payload p native ds.weaken)])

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

end Hstar.TreeExpr
