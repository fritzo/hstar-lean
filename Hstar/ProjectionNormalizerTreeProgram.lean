module

public import Hstar.BohmVariableApplicationProgram
public import Hstar.NormalizationTreeProgram
import Mathlib.Order.Fin.Basic

/-! # A finite program for projection normalization

The four recursive modes compute cuts, projected neutral spines, indexExpr
masking, and argument masking. The execution proof follows the existing
projection normalizer, using the verified normal-tree binding operations.
-/

@[expose] public section

namespace Hstar.TreeCode

def projectionCutInput {n : Nat} (p : EtaProjection) (b : Bohm n) : QuotedTree :=
  .node (nat 0) (.node (projection p) (bohm b))

def projectionSpineInput {n : Nat} (p : EtaProjection) (v : Fin n) (before after : BohmArgs n) : QuotedTree :=
  .node (nat 1) (.node (projection p) (.node (nat v.val) (.node (bohmArgs before) (bohmArgs after))))

def projectionMaskInput {n : Nat} (p : EtaProjection) (v : Fin n) (b : Bohm n) : QuotedTree :=
  .node (nat 2) (.node (projection p) (.node (nat v.val) (bohm b)))

def projectionMaskArgsInput {n : Nat} (p : EtaProjection) (v : Fin n) (bs : BohmArgs n) : QuotedTree :=
  .node (nat 3) (.node (projection p) (.node (nat v.val) (bohmArgs bs)))

def projectionStateEnv (k : Nat) (params : QuotedTree) : Fin 3 → QuotedTree :=
  Fin.cases params (Fin.cases (nat k) (fun _ => .node (nat k) params))

theorem nat_injective : Function.Injective nat := by
  intro a b h
  have he := congrArg getNat h
  simpa only [getNat_nat, Option.some.injEq] using he

theorem nat_fin_beq {n : Nat} (v w : Fin n) : (nat v.val == nat w.val) = (v == w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, nat_injective.eq_iff, Fin.ext_iff]

end Hstar.TreeCode

namespace Hstar.TreeExpr

def projectionCutCall {n : Nat} (p source : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 0)) (.node p source))

def projectionSpineCall {n : Nat} (p v before after : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 1)) (.node p (.node v (.node before after))))

def projectionMaskCall {n : Nat} (p v source : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 2)) (.node p (.node v source)))

def projectionMaskArgsCall {n : Nat} (p v args : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 3)) (.node p (.node v args)))

def projectionArrowNormal {n : Nat} (a b source : TreeExpr n) : TreeExpr n :=
  syntaxTag 3 (projectionCutCall b (projectionMaskCall a .leaf
    (.invoke bohmAppVarProgram (.node .leaf (.invoke bohmRenamingProgram
      (.node .leaf (.node (.literal (TreeCode.indexRenaming (.succ .identity))) source)))))))

def projectionCutMode : TreeExpr 3 :=
  let p := left (.var 0)
  let source := right (.var 0)
  let a := left (right p)
  let b := right (right p)
  dispatch (left p)
    [(TreeCode.nat 0, .literal (TreeCode.bohm (.bot : Bohm 0))),
     (TreeCode.nat 1, source),
     (TreeCode.nat 2, syntaxTag 2 (.node (projectionCutCall a source) (projectionCutCall b source))),
     (TreeCode.nat 3, projectionArrowNormal a b source)]

def projectionSpineMode : TreeExpr 3 :=
  let p := left (.var 0)
  let v := left (right (.var 0))
  let before := left (right (right (.var 0)))
  let after := right (right (right (.var 0)))
  let a := left (right p)
  let b := right (right p)
  dispatch (left p)
    [(TreeCode.nat 0, .literal (TreeCode.bohm (.bot : Bohm 0))),
     (TreeCode.nat 1, syntaxTag 5 (.node v (.invoke listAppendProgram (.node before after)))),
     (TreeCode.nat 2, syntaxTag 2 (.node
       (projectionSpineCall a v before after) (projectionSpineCall b v before after))),
     (TreeCode.nat 3, .branch after
       (projectionArrowNormal a b (syntaxTag 5 (.node v before)))
       (projectionSpineCall b.weaken2 v.weaken2
         (.invoke listAppendProgram (.node before.weaken2 (.node (projectionCutCall a.weaken2 (.var 1)) .leaf)))
         (.var 0)))]

def projectionMaskMode : TreeExpr 3 :=
  let p := left (.var 0)
  let v := left (right (.var 0))
  let source := right (right (.var 0))
  let payload := right source
  let a := left payload
  let b := right payload
  let args := projectionMaskArgsCall p v b
  dispatch (left source)
    [(TreeCode.nat 0, .literal (TreeCode.bohm (.bot : Bohm 0))),
     (TreeCode.nat 1, .literal (TreeCode.bohm (.top : Bohm 0))),
     (TreeCode.nat 2, syntaxTag 2 (.node (projectionMaskCall p v a) (projectionMaskCall p v b))),
     (TreeCode.nat 3, syntaxTag 3 (projectionMaskCall p (.node .leaf v) payload)),
     (TreeCode.nat 4, syntaxTag 4 (projectionMaskCall p v payload)),
     (TreeCode.nat 5, choose (equal a v)
       (projectionSpineCall p a .leaf args) (syntaxTag 5 (.node a args)))]

def projectionMaskArgsMode : TreeExpr 3 :=
  let p := left (.var 0)
  let v := left (right (.var 0))
  let source := right (right (.var 0))
  .branch source .leaf (.node
    (projectionMaskCall p.weaken2 v.weaken2 (.var 1)) (projectionMaskArgsCall p.weaken2 v.weaken2 (.var 0)))

def projectionNormalizerProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, projectionCutMode), (TreeCode.nat 1, projectionSpineMode),
     (TreeCode.nat 2, projectionMaskMode), (TreeCode.nat 3, projectionMaskArgsMode)])

theorem Eval.projectionCutCall {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {projection source : TreeExpr m} {p : EtaProjection} {t : Bohm n} {value : QuotedTree}
    (hp : Eval program env projection (TreeCode.projection p)) (ht : Eval program env source (TreeCode.bohm t))
    (hr : Eval program (fun _ => TreeCode.projectionCutInput p t) program value) :
    Eval program env (TreeExpr.projectionCutCall projection source) value :=
  .recur (.node (.literal _ _) (.node hp ht)) hr

theorem Eval.projectionSpineCall {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {projection indexExpr before after : TreeExpr m} {p : EtaProjection} {v : Fin n} {bs as : BohmArgs n} {value : QuotedTree}
    (hp : Eval program env projection (TreeCode.projection p)) (hv : Eval program env indexExpr (TreeCode.nat v.val))
    (hb : Eval program env before (TreeCode.bohmArgs bs)) (ha : Eval program env after (TreeCode.bohmArgs as))
    (hr : Eval program (fun _ => TreeCode.projectionSpineInput p v bs as) program value) :
    Eval program env (TreeExpr.projectionSpineCall projection indexExpr before after) value :=
  .recur (.node (.literal _ _) (.node hp (.node hv (.node hb ha)))) hr

theorem Eval.projectionMaskCall {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {projection indexExpr source : TreeExpr m} {p : EtaProjection} {v : Fin n} {t : Bohm n} {value : QuotedTree}
    (hp : Eval program env projection (TreeCode.projection p)) (hv : Eval program env indexExpr (TreeCode.nat v.val))
    (ht : Eval program env source (TreeCode.bohm t))
    (hr : Eval program (fun _ => TreeCode.projectionMaskInput p v t) program value) :
    Eval program env (TreeExpr.projectionMaskCall projection indexExpr source) value :=
  .recur (.node (.literal _ _) (.node hp (.node hv ht))) hr

theorem Eval.projectionMaskArgsCall {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {projection indexExpr source : TreeExpr m} {p : EtaProjection} {v : Fin n} {ts : BohmArgs n} {value : QuotedTree}
    (hp : Eval program env projection (TreeCode.projection p)) (hv : Eval program env indexExpr (TreeCode.nat v.val))
    (ht : Eval program env source (TreeCode.bohmArgs ts))
    (hr : Eval program (fun _ => TreeCode.projectionMaskArgsInput p v ts) program value) :
    Eval program env (TreeExpr.projectionMaskArgsCall projection indexExpr source) value :=
  .recur (.node (.literal _ _) (.node hp (.node hv ht))) hr

def ProjectionCutExec (p : EtaProjection) : Prop := ∀ {n : Nat} (t : Bohm n),
  Eval projectionNormalizerProgram (fun _ => TreeCode.projectionCutInput p t) projectionNormalizerProgram
    (TreeCode.bohm (p.normalizer.cut t))

def ProjectionSpineExec (p : EtaProjection) : Prop := ∀ {n : Nat} (v : Fin n) (before after : BohmArgs n),
  Eval projectionNormalizerProgram (fun _ => TreeCode.projectionSpineInput p v before after) projectionNormalizerProgram
    (TreeCode.bohm (p.normalizer.spine v before after))

def ProjectionMaskExec (p : EtaProjection) : Prop := ∀ {n : Nat} (v : Fin n) (t : Bohm n),
  Eval projectionNormalizerProgram (fun _ => TreeCode.projectionMaskInput p v t) projectionNormalizerProgram
    (TreeCode.bohm (p.normalizer.maskVar v t))

def ProjectionMaskArgsExec (p : EtaProjection) : Prop := ∀ {n : Nat} (v : Fin n) (args : BohmArgs n),
  Eval projectionNormalizerProgram (fun _ => TreeCode.projectionMaskArgsInput p v args) projectionNormalizerProgram
    (TreeCode.bohmArgs (p.normalizer.maskArgs v args))

theorem Eval.appendBohmArgs {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {before after : TreeExpr m} {bs as : BohmArgs n}
    (hb : Eval program env before (TreeCode.bohmArgs bs)) (ha : Eval program env after (TreeCode.bohmArgs as)) :
    Eval program env (.invoke listAppendProgram (.node before after)) (TreeCode.bohmArgs (bs.append as)) := by
  apply Eval.invoke (.node hb ha)
  rw [TreeCode.bohmArgs_append, TreeCode.bohmArgs_eq_list bs, TreeCode.bohmArgs_eq_list as]
  exact listAppendProgram_executes TreeCode.bohm bs.elems as.elems

theorem Eval.snocBohmArgs {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {before last : TreeExpr m} {bs : BohmArgs n} {b : Bohm n}
    (hb : Eval program env before (TreeCode.bohmArgs bs)) (ha : Eval program env last (TreeCode.bohm b)) :
    Eval program env (.invoke listAppendProgram (.node before (.node last .leaf))) (TreeCode.bohmArgs (bs.snoc b)) := by
  apply Eval.invoke (.node hb (.node ha (.leaf _)))
  rw [TreeCode.bohmArgs_snoc, TreeCode.bohmArgs_eq_list bs]
  exact listAppendProgram_executes TreeCode.bohm bs.elems [b]

theorem Eval.projectionArrowNormal {m n : Nat} {env : Fin m → QuotedTree}
    {domain codomain source : TreeExpr m} {a b : EtaProjection} {t : Bohm n}
    (ha : Eval projectionNormalizerProgram env domain (TreeCode.projection a))
    (hb : Eval projectionNormalizerProgram env codomain (TreeCode.projection b))
    (ht : Eval projectionNormalizerProgram env source (TreeCode.bohm t))
    (hm : ProjectionMaskExec a) (hc : ProjectionCutExec b) :
    Eval projectionNormalizerProgram env (TreeExpr.projectionArrowNormal domain codomain source)
      (TreeCode.bohm (ProjectionNormalizer.arrowCut a.normalizer b.normalizer t)) := by
  have hshift := Eval.invoke (Eval.node (Eval.leaf _) (Eval.node (Eval.literal _ _) ht))
    (bohmRenamingProgram_executes t (.succ .identity) Fin.succ (fun _ => rfl))
  have happ := Eval.invoke (Eval.node (Eval.leaf _) hshift) (bohmAppVarProgram_executes (t.rename Fin.succ) 0)
  exact .syntaxTag (.projectionCutCall hb
    (.projectionMaskCall ha (.leaf _) happ (hm 0 _)) (hc _))

mutual

theorem projectionMask_executes_of_spine {n : Nat} (p : EtaProjection) (hs : ProjectionSpineExec p)
    (v : Fin n) (t : Bohm n) :
    Eval projectionNormalizerProgram (fun _ => TreeCode.projectionMaskInput p v t) projectionNormalizerProgram
      (TreeCode.bohm (p.normalizer.maskVar v t)) :=
  match t with
  | .bot => by
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.second (.second (.var _ 0))))
      (by rfl)
    exact .literal _ _
  | .top => by
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.second (.second (.var _ 0))))
      (by rfl)
    exact .literal _ _
  | .join a b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.second (.second (.var _ 0))))
      (by rfl)
    exact .syntaxTag (.node
      (.projectionMaskCall (.first (.var _ 0)) (.first (.second (.var _ 0)))
        (.first (.second (.second (.second (.var _ 0))))) (projectionMask_executes_of_spine p hs v a))
      (.projectionMaskCall (.first (.var _ 0)) (.first (.second (.var _ 0)))
        (.second (.second (.second (.second (.var _ 0))))) (projectionMask_executes_of_spine p hs v b)))
  | .lam b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.second (.second (.var _ 0))))
      (by rfl)
    exact .syntaxTag (.projectionMaskCall (.first (.var _ 0)) (.node (.leaf _) (.first (.second (.var _ 0))))
      (.second (.second (.second (.var _ 0)))) (projectionMask_executes_of_spine p hs v.succ b))
  | .kon b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.second (.second (.var _ 0))))
      (by rfl)
    exact .syntaxTag (.projectionMaskCall (.first (.var _ 0)) (.first (.second (.var _ 0)))
      (.second (.second (.second (.var _ 0)))) (projectionMask_executes_of_spine p hs v b))
  | .head w args => by
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.dispatch_lookup (.first (.second (.second (.var _ 0)))) (by rfl)
    let env : Fin 3 → QuotedTree := TreeCode.projectionStateEnv 2
      (.node (TreeCode.projection p) (.node (TreeCode.nat v.val) (TreeCode.bohm (.head w args))))
    have he := Eval.equal (program := projectionNormalizerProgram) (env := env)
      (Eval.first (Eval.second (Eval.second (Eval.second (Eval.var _ 0)))))
      (Eval.first (Eval.second (Eval.var _ 0)))
    change Eval _ _ _ (TreeFunction.boolean (TreeCode.nat w.val == TreeCode.nat v.val)) at he
    rw [TreeCode.nat_fin_beq] at he
    by_cases hw : w = v
    · subst w
      rw [beq_self_eq_true] at he
      simp only [ProjectionNormalizer.maskVar, ↓reduceIte]
      apply Eval.choose_true he
      exact .projectionSpineCall (.first (.var _ 0)) (.first (.second (.second (.second (.var _ 0))))) (.leaf _)
        (.projectionMaskArgsCall (.first (.var _ 0)) (.first (.second (.var _ 0)))
          (.second (.second (.second (.second (.var _ 0))))) (projectionMaskArgs_executes_of_spine p hs v args)) (hs v .nil _)
    · rw [beq_eq_false_iff_ne.mpr hw] at he
      simp only [ProjectionNormalizer.maskVar, hw, ↓reduceIte]
      apply Eval.choose_false he
      exact .syntaxTag (.node (.first (.second (.second (.second (.var _ 0)))))
        (.projectionMaskArgsCall (.first (.var _ 0)) (.first (.second (.var _ 0)))
          (.second (.second (.second (.second (.var _ 0))))) (projectionMaskArgs_executes_of_spine p hs v args)))

theorem projectionMaskArgs_executes_of_spine {n : Nat} (p : EtaProjection) (hs : ProjectionSpineExec p)
    (v : Fin n) (args : BohmArgs n) :
    Eval projectionNormalizerProgram (fun _ => TreeCode.projectionMaskArgsInput p v args) projectionNormalizerProgram
      (TreeCode.bohmArgs (p.normalizer.maskArgs v args)) :=
  match args with
  | .nil => by
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchLeaf (.second (.second (.var _ 0))) (.leaf _)
  | .cons t args => by
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.branchNode (.second (.second (.var _ 0)))
    exact .node
      (.projectionMaskCall (.first (.var _ 2)) (.first (.second (.var _ 2))) (.var _ 1)
        (projectionMask_executes_of_spine p hs v t))
      (.projectionMaskArgsCall (.first (.var _ 2)) (.first (.second (.var _ 2))) (.var _ 0)
        (projectionMaskArgs_executes_of_spine p hs v args))

end

/-- The order of this induction is cut, spine, then masking. Arrow cuts use
only their domain and codomain normalizers; a spine with no remaining
arguments uses the already constructed cut operation. -/
theorem projectionNormalizer_executes (p : EtaProjection) : ProjectionCutExec p ∧ ProjectionSpineExec p := by
  induction p with
  | bot =>
    constructor
    · intro n t
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact Eval.dispatch_lookup (.first (.first (.var _ 0)))
        (by rfl) (.literal _ _)
    · intro n v before after
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact Eval.dispatch_lookup (.first (.first (.var _ 0)))
        (by rfl) (.literal _ _)
  | identity =>
    constructor
    · intro n t
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl) (.second (.var _ 0))
    · intro n v before after
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
      exact .syntaxTag (.node (.first (.second (.var _ 0)))
        (.appendBohmArgs (.first (.second (.second (.var _ 0)))) (.second (.second (.second (.var _ 0))))))
  | join a b ha hb =>
    constructor
    · intro n t
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
      exact .syntaxTag (.node
        (.projectionCutCall (.first (.second (.first (.var _ 0)))) (.second (.var _ 0)) (ha.1 t))
        (.projectionCutCall (.second (.second (.first (.var _ 0)))) (.second (.var _ 0)) (hb.1 t)))
    · intro n v before after
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
      exact .syntaxTag (.node
        (.projectionSpineCall (.first (.second (.first (.var _ 0)))) (.first (.second (.var _ 0)))
          (.first (.second (.second (.var _ 0)))) (.second (.second (.second (.var _ 0)))) (ha.2 v before after))
        (.projectionSpineCall (.second (.second (.first (.var _ 0)))) (.first (.second (.var _ 0)))
          (.first (.second (.second (.var _ 0)))) (.second (.second (.second (.var _ 0)))) (hb.2 v before after)))
  | arrow a b ha hb =>
    have ma : ProjectionMaskExec a := by
      intro n v t
      exact projectionMask_executes_of_spine a ha.2 v t
    constructor
    · intro n t
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
      exact .projectionArrowNormal (.first (.second (.first (.var _ 0))))
        (.second (.second (.first (.var _ 0)))) (.second (.var _ 0)) ma hb.1
    · intro n v before after
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      apply Eval.dispatch_lookup (.first (.first (.var _ 0))) (by rfl)
      cases after with
      | nil =>
        apply Eval.branchLeaf (.second (.second (.second (.var _ 0))))
        exact .projectionArrowNormal (.first (.second (.first (.var _ 0))))
          (.second (.second (.first (.var _ 0))))
          (.syntaxTag (.node (.first (.second (.var _ 0))) (.first (.second (.second (.var _ 0)))))) ma hb.1
      | cons x xs =>
        apply Eval.branchNode (.second (.second (.second (.var _ 0))))
        exact .projectionSpineCall (.second (.second (.first (.var _ 2)))) (.first (.second (.var _ 2)))
          (.snocBohmArgs (.first (.second (.second (.var _ 2))))
            (.projectionCutCall (.first (.second (.first (.var _ 2)))) (.var _ 1) (ha.1 x)))
          (.var _ 0) (hb.2 v (before.snoc (a.normalizer.cut x)) xs)

theorem projectionCutProgram_executes {n : Nat} (p : EtaProjection) (t : Bohm n) :
    Eval projectionNormalizerProgram (fun _ => TreeCode.projectionCutInput p t) projectionNormalizerProgram
      (TreeCode.bohm (p.normalizer.cut t)) := (projectionNormalizer_executes p).1 t

theorem projectionSpineProgram_executes {n : Nat} (p : EtaProjection) (v : Fin n) (before after : BohmArgs n) :
    Eval projectionNormalizerProgram (fun _ => TreeCode.projectionSpineInput p v before after) projectionNormalizerProgram
      (TreeCode.bohm (p.normalizer.spine v before after)) := (projectionNormalizer_executes p).2 v before after

theorem projectionMaskProgram_executes {n : Nat} (p : EtaProjection) (v : Fin n) (t : Bohm n) :
    Eval projectionNormalizerProgram (fun _ => TreeCode.projectionMaskInput p v t) projectionNormalizerProgram
      (TreeCode.bohm (p.normalizer.maskVar v t)) :=
  projectionMask_executes_of_spine p (projectionNormalizer_executes p).2 v t

theorem projectionMaskArgsProgram_executes {n : Nat} (p : EtaProjection) (v : Fin n) (ts : BohmArgs n) :
    Eval projectionNormalizerProgram (fun _ => TreeCode.projectionMaskArgsInput p v ts) projectionNormalizerProgram
      (TreeCode.bohmArgs (p.normalizer.maskArgs v ts)) :=
  projectionMaskArgs_executes_of_spine p (projectionNormalizer_executes p).2 v ts

end Hstar.TreeExpr
