module

public import Hstar.TreeParserBuilders
public import Hstar.TreeDispatch
public import Hstar.LambdaSubstitution

/-! # Finite executable maps of de Bruijn indices

A renaming uses identity, output successor, and an explicit zero/positive
case. This represents lifting and variable-only beta substitution without
building an array indexed by the entire ambient context.
-/

@[expose] public section

namespace Hstar

inductive IndexRenaming where
  | identity
  | succ (tail : IndexRenaming)
  | cons (head : Nat) (tail : IndexRenaming)

def IndexRenaming.apply : IndexRenaming → Nat → Nat
  | .identity, v => v
  | .succ r, v => r.apply v + 1
  | .cons head _, 0 => head
  | .cons _ tail, v + 1 => tail.apply v

def IndexRenaming.lift (r : IndexRenaming) : IndexRenaming := .cons 0 (.succ r)

def IndexRenaming.Represents {n m : Nat} (r : IndexRenaming) (ρ : Fin n → Fin m) : Prop :=
  ∀ v, r.apply v.val = (ρ v).val

theorem IndexRenaming.Represents.lift {n m : Nat} {r : IndexRenaming} {ρ : Fin n → Fin m}
    (h : r.Represents ρ) : r.lift.Represents (LambdaKappa.liftRen ρ) := by
  intro v
  exact Fin.cases rfl (fun i => congrArg Nat.succ (h i)) v

namespace TreeCode

def indexRenaming : IndexRenaming → QuotedTree
  | .identity => tag 0
  | .succ r => tag 1 (indexRenaming r)
  | .cons v r => tag 2 (.node (nat v) (indexRenaming r))

end TreeCode

namespace TreeExpr

def liftedIndexMap {n : Nat} (mapping : TreeExpr n) : TreeExpr n :=
  .node (.literal (TreeCode.nat 2)) (.node .leaf (.node (.literal (TreeCode.nat 1)) mapping))

def indexRenamingProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .var 2),
     (TreeCode.nat 1, .node .leaf (.recur (.node (.var 0) (.var 2)))),
     (TreeCode.nat 2, .branch (.var 0) .leaf
       (.branch (.var 4) (.var 1) (.recur (.node (.var 2) (.var 0)))))]))

theorem Eval.liftedIndexMap {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {mapping : TreeExpr m} {r : IndexRenaming} (h : Eval program env mapping (TreeCode.indexRenaming r)) :
    Eval program env (TreeExpr.liftedIndexMap mapping) (TreeCode.indexRenaming r.lift) :=
  .node (.literal _ _) (.node (.leaf _) (.node (.literal _ _) h))


theorem indexRenamingProgram_executes (r : IndexRenaming) (v : Nat) :
    Eval indexRenamingProgram (fun _ => .node (TreeCode.indexRenaming r) (TreeCode.nat v)) indexRenamingProgram
      (TreeCode.nat (r.apply v)) := by
  induction r generalizing v with
  | identity =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .var 2) (by rfl) (.var _ _)
  | succ r ih =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _)
      (selected := .node .leaf (.recur (.node (.var 0) (.var 2)))) (by rfl)
    exact .node (.leaf _) (.recur (.node (.var _ _) (.var _ _)) (ih v))
  | cons head tail ih =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := .branch (.var 0) .leaf
      (.branch (.var 4) (.var 1) (.recur (.node (.var 2) (.var 0))))) (by rfl)
    apply Eval.branchNode (.var _ _)
    cases v with
    | zero => exact .branchLeaf (.var _ _) (.var _ _)
    | succ v => exact .branchNode (.var _ _) (.recur (.node (.var _ _) (.var _ _)) (ih v))

end TreeExpr
end Hstar
