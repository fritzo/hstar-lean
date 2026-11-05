module

public import Hstar.BoundedNatTreeProgram
public import Hstar.TreeDispatch
import Mathlib.Data.Fin.Basic

/-!
# Capture-avoiding shifts of quoted scoped programs

Only free indices at or above a supplied cutoff are raised. A lambda
increments the cutoff; a kappa node retains it. This is the first syntax
operation needed to check beta steps in normalization certificates.
-/

@[expose] public section

namespace Hstar

namespace CutProgram

def raiseRen {n : Nat} (cutoff : Nat) (v : Fin n) : Fin (n + 1) :=
  ⟨if v.val < cutoff then v.val else v.val + 1, by split <;> have := v.isLt <;> omega⟩

theorem raiseRen_zero {n : Nat} : @raiseRen n 0 = Fin.succ := by
  funext v
  apply Fin.ext
  simp [raiseRen]

theorem lift_raiseRen {n : Nat} (cutoff : Nat) :
    LambdaKappa.liftRen (@raiseRen n cutoff) = raiseRen (cutoff + 1) := by
  funext v
  refine Fin.cases ?_ (fun j => ?_) v
  · apply Fin.ext
    simp [LambdaKappa.liftRen, raiseRen]
  · apply Fin.ext
    by_cases h : j.val < cutoff <;> simp [LambdaKappa.liftRen, raiseRen, h]

end CutProgram

namespace TreeCode

private theorem program_raise_var {n : Nat} (cutoff : Nat) (v : Fin n) :
    program ((CutProgram.var v).rename (CutProgram.raiseRen cutoff)) =
      if v.val < cutoff then program (.var v) else tag 0 (.node .leaf (nat v.val)) := by
  by_cases h : v.val < cutoff <;> simp [CutProgram.rename, CutProgram.raiseRen, program, tag, nat, h]

theorem boundedNat_nat (bound v : Nat) :
    boundedNat bound (nat v) = if v < bound then Option.some v else none := by
  rw [boundedNat_eq, getNat_nat]
  rfl

end TreeCode

namespace TreeExpr

def raiseVariable : TreeExpr 5 :=
  choose (.invoke boundedNatProgram (.node (.var 3) (.var 0))) (.var 2)
    (.node (.literal (TreeCode.nat 0)) (.node .leaf (.var 0)))

def raiseBinary (k : Nat) : TreeExpr 5 :=
  .branch (.var 0) .leaf
    (.node (.literal (TreeCode.nat k)) (.node
      (.recur (.node (.var 5) (.var 1))) (.recur (.node (.var 5) (.var 0)))))

def raiseCut : TreeExpr 5 :=
  .branch (.var 0) .leaf (.node (.literal (TreeCode.nat 7))
    (.node (.var 1) (.recur (.node (.var 5) (.var 0)))))

def raiseProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) .leaf
    (dispatch (.var 1)
      [(TreeCode.nat 0, raiseVariable),
       (TreeCode.nat 1, .literal (TreeCode.program (.bot : CutProgram 0))),
       (TreeCode.nat 2, .literal (TreeCode.program (.top : CutProgram 0))),
       (TreeCode.nat 3, raiseBinary 3), (TreeCode.nat 4, raiseBinary 4),
       (TreeCode.nat 5, .node (.literal (TreeCode.nat 5))
         (.recur (.node (.node .leaf (.var 3)) (.var 0)))),
       (TreeCode.nat 6, .node (.literal (TreeCode.nat 6)) (.recur (.node (.var 3) (.var 0)))),
       (TreeCode.nat 7, raiseCut)]))

theorem raiseProgram_executes {n : Nat} (cutoff : Nat) (t : CutProgram n) :
    Eval raiseProgram (fun _ => .node (TreeCode.nat cutoff) (TreeCode.program t)) raiseProgram
      (TreeCode.program (t.rename (CutProgram.raiseRen cutoff))) :=
  match t with
  | .var v => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := raiseVariable) (by rfl)
    have hc := boundedNatProgram_executes cutoff (TreeCode.nat v.val)
    rw [TreeCode.boundedNat_nat] at hc
    rw [TreeCode.program_raise_var]
    by_cases h : v.val < cutoff
    · rw [ite_eq_left h] at hc ⊢
      exact .choose_true (.invoke (.node (.var _ _) (.var _ _)) hc) (.var _ _)
    · rw [ite_eq_right h] at hc ⊢
      exact .choose_false (.invoke (.node (.var _ _) (.var _ _)) hc)
        (.node (.literal _ _) (.node (.leaf _) (.var _ _)))
  | .bot => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.program (.bot : CutProgram 0)))
      (by rfl) (.literal _ _)
  | .top => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.program (.top : CutProgram 0)))
      (by rfl) (.literal _ _)
  | .app f x => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := raiseBinary 3) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact .node (.literal _ _) (.node
      (.recur (.node (.var _ _) (.var _ _)) (raiseProgram_executes cutoff f))
      (.recur (.node (.var _ _) (.var _ _)) (raiseProgram_executes cutoff x)))
  | .join f x => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := raiseBinary 4) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact .node (.literal _ _) (.node
      (.recur (.node (.var _ _) (.var _ _)) (raiseProgram_executes cutoff f))
      (.recur (.node (.var _ _) (.var _ _)) (raiseProgram_executes cutoff x)))
  | .lam b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _)
      (selected := .node (.literal (TreeCode.nat 5)) (.recur (.node (.node .leaf (.var 3)) (.var 0)))) (by rfl)
    rw [CutProgram.rename, CutProgram.lift_raiseRen]
    exact .node (.literal _ _)
      (.recur (.node (.node (.leaf _) (.var _ _)) (.var _ _)) (raiseProgram_executes (cutoff + 1) b))
  | .kon b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _)
      (selected := .node (.literal (TreeCode.nat 6)) (.recur (.node (.var 3) (.var 0)))) (by rfl)
    exact .node (.literal _ _) (.recur (.node (.var _ _) (.var _ _)) (raiseProgram_executes cutoff b))
  | .cut p b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := raiseCut) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact .node (.literal _ _) (.node (.var _ _)
      (.recur (.node (.var _ _) (.var _ _)) (raiseProgram_executes cutoff b)))

end TreeExpr
end Hstar
