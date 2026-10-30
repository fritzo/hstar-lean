module

public import Hstar.ProjectionNormalizerTreeProgram
public import Hstar.IgnoredMasks

/-! # Projection flags, ignored prefixes, and residual normal forms -/

@[expose] public section

namespace Hstar.TreeExpr

def boolOr {n : Nat} (a b : TreeExpr n) : TreeExpr n := choose a (.literal (TreeFunction.boolean true)) b

theorem Eval.boolOr {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {a b : TreeExpr m} {x y : Bool} (ha : Eval program env a (TreeFunction.boolean x))
    (hb : Eval program env b (TreeFunction.boolean y)) :
    Eval program env (TreeExpr.boolOr a b) (TreeFunction.boolean (x || y)) := by
  cases x with
  | false => exact .choose_false ha hb
  | true => exact .choose_true ha (.literal _ _)

def projectionTopFlagProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .leaf), (TreeCode.nat 1, .literal (TreeFunction.boolean true)),
     (TreeCode.nat 2, .branch (.var 0) .leaf (boolOr (.recur (.var 1)) (.recur (.var 0)))),
     (TreeCode.nat 3, .branch (.var 0) .leaf (.recur (.var 0)))])

theorem projectionTopFlagProgram_executes (p : EtaProjection) :
    Eval projectionTopFlagProgram (fun _ => TreeCode.projection p) projectionTopFlagProgram (TreeFunction.boolean p.topFlag) := by
  induction p with
  | bot =>
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (by rfl) (.leaf _)
  | identity =>
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (by rfl) (.literal _ _)
  | join a b ha hb =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchNode (.var _ _) (.boolOr (.recur (.var _ 1) ha) (.recur (.var _ 0) hb))
  | arrow a b _ hb =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchNode (.var _ _) (.recur (.var _ 0) hb)

def projectionDropProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) (.var 1) (.branch (.var 3) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .var 5), (TreeCode.nat 1, .var 5),
     (TreeCode.nat 2, .branch (.var 0) .leaf (syntaxTag 2 (.node
       (.recur (.node (.var 1) (.var 6))) (.recur (.node (.var 0) (.var 6)))))),
     (TreeCode.nat 3, .branch (.var 0) .leaf (.recur (.node (.var 0) (.var 4))))])))

theorem projectionDropProgram_executes (p : EtaProjection) (count : Nat) :
    Eval projectionDropProgram (fun _ => .node (TreeCode.projection p) (TreeCode.nat count)) projectionDropProgram
      (TreeCode.projection (p.drop count)) := by
  induction p generalizing count with
  | bot =>
    apply Eval.branchNode (.var _ _)
    cases count with
    | zero => exact .branchLeaf (.var _ _) (.var _ 1)
    | succ count =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      exact Eval.dispatch_lookup (.var _ _) (by rfl) (.var _ 5)
  | identity =>
    apply Eval.branchNode (.var _ _)
    cases count with
    | zero => exact .branchLeaf (.var _ _) (.var _ 1)
    | succ count =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      exact Eval.dispatch_lookup (.var _ _) (by rfl) (.var _ 5)
  | join a b ha hb =>
    apply Eval.branchNode (.var _ _)
    cases count with
    | zero => exact .branchLeaf (.var _ _) (.var _ 1)
    | succ count =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact .branchNode (.var _ _) (.syntaxTag (.node
        (.recur (.node (.var _ 1) (.var _ 6)) (ha (count + 1)))
        (.recur (.node (.var _ 0) (.var _ 6)) (hb (count + 1)))))
  | arrow a b _ hb =>
    apply Eval.branchNode (.var _ _)
    cases count with
    | zero => exact .branchLeaf (.var _ _) (.var _ 1)
    | succ count =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact .branchNode (.var _ _) (.recur (.node (.var _ 0) (.var _ 4)) (hb count))

def bohmIgnoreProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1) (.var 0)
    (syntaxTag 4 (.recur (.node (.var 0) (.var 2)))))

theorem bohmIgnoreProgram_executes {n : Nat} (count : Nat) (t : Bohm n) :
    Eval bohmIgnoreProgram (fun _ => .node (TreeCode.nat count) (TreeCode.bohm t)) bohmIgnoreProgram
      (TreeCode.bohm (Bohm.ignore count t)) := by
  induction count with
  | zero => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.var _ 0))
  | succ count ih => exact .branchNode (.var _ _) (.branchNode (.var _ _)
      (.syntaxTag (.recur (.node (.var _ 0) (.var _ 2)) ih)))

def natSubProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) (.var 1)
    (.branch (.var 3) .leaf (.recur (.node (.var 0) (.var 2)))))

theorem natSubProgram_executes (m n : Nat) :
    Eval natSubProgram (fun _ => .node (TreeCode.nat m) (TreeCode.nat n)) natSubProgram (TreeCode.nat (m - n)) := by
  induction n generalizing m with
  | zero => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.var _ 1))
  | succ n ih =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    cases m with
    | zero =>
      rw [Nat.zero_sub]
      exact .branchLeaf (.var _ _) (.leaf _)
    | succ m =>
      rw [Nat.add_sub_add_right]
      exact .branchNode (.var _ _) (.recur (.node (.var _ 0) (.var _ 2)) (ih m))

def ignoredPrefixProgram : TreeExpr 1 :=
  let p := left (.var 0)
  let k := left (right (.var 0))
  let count := left (right (right (.var 0)))
  let source := right (right (right (.var 0)))
  .invoke projectionNormalizerProgram (.node (.literal (TreeCode.nat 0)) (.node
    (.invoke projectionDropProgram (.node p count))
    (.invoke bohmIgnoreProgram (.node (.invoke natSubProgram (.node k count)) source))))

theorem ignoredPrefixProgram_executes {n : Nat} (p : EtaProjection) (k count : Nat) (t : Bohm n) :
    Eval ignoredPrefixProgram (fun _ => .node (TreeCode.projection p)
      (.node (TreeCode.nat k) (.node (TreeCode.nat count) (TreeCode.bohm t)))) ignoredPrefixProgram
      (TreeCode.bohm (ignoredPrefixNormal p k count t)) :=
  .invoke (.node (.literal _ _) (.node
    (.invoke (.node (.first (.var _ 0)) (.first (.second (.second (.var _ 0))))) (projectionDropProgram_executes p count))
    (.invoke (.node (.invoke (.node (.first (.second (.var _ 0))) (.first (.second (.second (.var _ 0)))))
      (natSubProgram_executes k count)) (.second (.second (.second (.var _ 0)))))
      (bohmIgnoreProgram_executes (k - count) t)))) (projectionCutProgram_executes (p.drop count) (Bohm.ignore (k - count) t))

end Hstar.TreeExpr
