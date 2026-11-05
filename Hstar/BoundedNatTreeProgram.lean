module

public import Hstar.TreeOptionProgram
import Mathlib.Data.Option.Basic

/-!
# Checking unary natural indices against a scope bound

The program receives a canonical bound and an arbitrary proposed index.
It rejects malformed numbers and indices outside the bound. This is the
variable check needed by scoped cut-program and certificate parsing.
-/

@[expose] public section

namespace Hstar

namespace TreeCode

def boundedNat : Nat → QuotedTree → Option Nat
  | 0, _ => none
  | _ + 1, .leaf => some 0
  | n + 1, .node .leaf k => Nat.succ <$> boundedNat n k
  | _ + 1, .node (.node _ _) _ => none

theorem boundedNat_eq (n : Nat) (code : QuotedTree) : boundedNat n code =
    (getNat code).bind (fun v => if v < n then some v else none) := by
  induction n generalizing code with
  | zero =>
    cases getNat code <;> simp [boundedNat]
  | succ n ih =>
    cases code with
    | leaf => simp [boundedNat, getNat]
    | node a b =>
      cases a with
      | node c d => simp [boundedNat, getNat]
      | leaf =>
        rw [boundedNat, ih]
        cases h : getNat b with
        | none => simp [getNat, h]
        | some k =>
          by_cases hk : k < n <;> simp [getNat, h, hk]

end TreeCode

namespace TreeExpr

/-- Increment the number inside an optional result. This constructs a unary
natural, rather than a tagged syntax node. -/
def optionSucc {n : Nat} (t : TreeExpr n) : TreeExpr n :=
  bindOption t (some (.node .leaf (.var 0)))

theorem Eval.optionSucc {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {t : TreeExpr n} {x : Option Nat} (ht : Eval program env t (TreeCode.optional TreeCode.nat x)) :
    Eval program env (TreeExpr.optionSucc t) (TreeCode.optional TreeCode.nat (Nat.succ <$> x)) := by
  cases x with
  | none => exact .bindOption_none ht
  | some x => exact .bindOption_some ht (.node (.leaf _) (.node (.leaf _) (.var _ _)))

def boundedNatProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf
    (.branch (.var 1) .leaf
      (.branch (.var 2) (.literal (.node .leaf .leaf))
        (.branch (.var 1) (optionSucc (.recur (.node (.var 2) (.var 0)))) .leaf)))

theorem boundedNatProgram_executes (n : Nat) (code : QuotedTree) :
    Eval boundedNatProgram (fun _ => .node (TreeCode.nat n) code) boundedNatProgram
      (TreeCode.optional TreeCode.nat (TreeCode.boundedNat n code)) := by
  induction n generalizing code with
  | zero => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.leaf _))
  | succ n ih =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    cases code with
    | leaf => exact .branchLeaf (.var _ _) (.literal _ _)
    | node a b =>
      apply Eval.branchNode (.var _ _)
      cases a with
      | node c d => exact .branchNode (.var _ _) (.leaf _)
      | leaf =>
        exact .branchLeaf (.var _ _) (.optionSucc (.recur (.node (.var _ _) (.var _ _)) (ih b)))

end TreeExpr
end Hstar
