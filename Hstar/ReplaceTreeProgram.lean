module

public import Hstar.ShiftTreeProgram
public import Hstar.TreeParserBuilders
import Mathlib.Order.Fin.Basic

/-!
# Capture-avoiding replacement for checking beta steps

A position selects one variable to replace. Smaller bound indices retain
their identity, and larger free indices decrease by one. Under lambda,
the position and replacement are shifted together; kappa leaves both alone.
-/

@[expose] public section

namespace Hstar

namespace CutProgram

def replaceSub {n : Nat} (position : Fin (n + 1)) (x : CutProgram n)
    (v : Fin (n + 1)) : CutProgram n :=
  if hl : v.val < position.val then .var ⟨v.val, by have := position.isLt; omega⟩
  else if he : v = position then x
  else .var ⟨v.val - 1, by
    have hv := v.isLt
    have hp := position.isLt
    have hn : v.val ≠ position.val := fun h => he (Fin.ext h)
    omega⟩

theorem replaceSub_zero {n : Nat} (x : CutProgram n) :
    replaceSub 0 x = Fin.cases x (fun v => CutProgram.var v) := by
  funext v
  refine Fin.cases ?_ (fun j => ?_) v
  · simp [replaceSub]
  · simp [replaceSub]

theorem lift_replaceSub {n : Nat} (position : Fin (n + 1)) (x : CutProgram n) :
    liftSub (replaceSub position x) = replaceSub position.succ (x.rename Fin.succ) := by
  funext v
  refine Fin.cases ?_ (fun j => ?_) v
  · simp [liftSub, replaceSub]
  · by_cases hl : j.val < position.val
    · simp only [liftSub, Fin.cases_succ, replaceSub, Fin.val_succ,
        Nat.add_lt_add_iff_right, hl, ↓reduceDIte, rename]
      rfl
    · by_cases he : j = position
      · subst j
        simp [liftSub, replaceSub]
      · have hn : j.val ≠ position.val := fun h => he (Fin.ext h)
        have hpos : 0 < j.val := by omega
        simp only [liftSub, Fin.cases_succ, replaceSub, Fin.val_succ,
          Nat.add_lt_add_iff_right, hl, ↓reduceDIte, Fin.succ_inj, he, rename]
        apply congrArg CutProgram.var
        apply Fin.ext
        change j.val - 1 + 1 = j.val + 1 - 1
        omega

end CutProgram

namespace TreeCode

private theorem nat_second (n : Nat) : (nat n).second = nat (n - 1) := by cases n <;> rfl

private theorem nat_inj (a b : Nat) : nat a = nat b ↔ a = b := by
  constructor
  · intro h
    have he := congrArg getNat h
    simpa only [getNat_nat, Option.some.injEq] using he
  · exact congrArg nat

private theorem nat_fin_beq {n : Nat} (v w : Fin n) :
    ((nat v.val) == (nat w.val)) = (v == w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, nat_inj, Fin.val_inj]

private theorem program_replace_var {n : Nat} (position : Fin (n + 1)) (x : CutProgram n) (v : Fin (n + 1)) :
    program (CutProgram.replaceSub position x v) =
      if v.val < position.val then program (.var v)
      else if v = position then program x else tag 0 (nat v.val).second := by
  by_cases hl : v.val < position.val <;> by_cases he : v = position <;>
    simp [CutProgram.replaceSub, hl, he, program, tag, nat_second]

end TreeCode
namespace TreeExpr

def replaceVariable : TreeExpr 7 :=
  choose (.invoke boundedNatProgram (.node (.var 5) (.var 0))) (.var 2)
    (choose (equal (.var 0) (.var 5)) (.var 3)
      (.node (.literal (TreeCode.nat 0)) (right (.var 0))))

theorem Eval.replaceVariable {program : TreeExpr 1} {env : Fin 7 → QuotedTree} {n : Nat}
    {position v : Fin (n + 1)} {x : CutProgram n}
    (hp : Eval program env (.var 5) (TreeCode.nat position.val))
    (hx : Eval program env (.var 3) (TreeCode.program x))
    (hs : Eval program env (.var 2) (TreeCode.program (.var v)))
    (hv : Eval program env (.var 0) (TreeCode.nat v.val)) :
    Eval program env TreeExpr.replaceVariable (TreeCode.program (CutProgram.replaceSub position x v)) := by
  have hc := boundedNatProgram_executes position.val (TreeCode.nat v.val)
  rw [TreeCode.boundedNat_nat] at hc
  rw [TreeCode.program_replace_var]
  by_cases hl : v.val < position.val
  · rw [ite_eq_left hl] at hc ⊢
    exact .choose_true (.invoke (.node hp hv) hc) hs
  · rw [ite_eq_right hl] at hc ⊢
    apply Eval.choose_false (.invoke (.node hp hv) hc)
    have ht : Eval program env (TreeExpr.equal (.var 0) (.var 5)) (TreeFunction.boolean (v == position)) := by
      rw [← TreeCode.nat_fin_beq]
      exact .equal hv hp
    by_cases he : v = position
    · rw [ite_eq_left he]
      have ht' : Eval program env (TreeExpr.equal (.var 0) (.var 5)) (.node .leaf .leaf) := by
        simpa only [he, beq_self_eq_true, TreeFunction.boolean] using ht
      exact .choose_true ht' hx
    · rw [ite_eq_right he]
      have hb : (v == position) = false := by simp [he]
      rw [hb] at ht
      exact .choose_false ht (.node (.literal _ _) (.second hv))

def replaceBinary (k : Nat) : TreeExpr 7 :=
  .branch (.var 0) .leaf (.node (.literal (TreeCode.nat k)) (.node
    (.recur (triple (.var 7) (.var 5) (.var 1)))
    (.recur (triple (.var 7) (.var 5) (.var 0)))))

def replaceCut : TreeExpr 7 :=
  .branch (.var 0) .leaf (.node (.literal (TreeCode.nat 7))
    (.node (.var 1) (.recur (triple (.var 7) (.var 5) (.var 0)))))

def replaceProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) .leaf (.branch (.var 0) .leaf
    (dispatch (.var 1)
      [(TreeCode.nat 0, replaceVariable),
       (TreeCode.nat 1, .literal (TreeCode.program (.bot : CutProgram 0))),
       (TreeCode.nat 2, .literal (TreeCode.program (.top : CutProgram 0))),
       (TreeCode.nat 3, replaceBinary 3), (TreeCode.nat 4, replaceBinary 4),
       (TreeCode.nat 5, .node (.literal (TreeCode.nat 5)) (.recur
         (triple (.node .leaf (.var 5)) (.invoke raiseProgram (.node .leaf (.var 3))) (.var 0)))),
       (TreeCode.nat 6, .node (.literal (TreeCode.nat 6))
         (.recur (triple (.var 5) (.var 3) (.var 0)))),
       (TreeCode.nat 7, replaceCut)])))

theorem replaceProgram_executes {n : Nat} (position : Fin (n + 1)) (x : CutProgram n)
    (body : CutProgram (n + 1)) :
    Eval replaceProgram (fun _ => .node (TreeCode.nat position.val)
      (.node (TreeCode.program x) (TreeCode.program body))) replaceProgram
      (TreeCode.program (body.subst (CutProgram.replaceSub position x))) :=
  match body with
  | .var v => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := replaceVariable) (by rfl)
    exact .replaceVariable (.var _ _) (.var _ _) (.var _ _) (.var _ _)
  | .bot => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.program (.bot : CutProgram 0)))
      (by rfl) (.literal _ _)
  | .top => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.program (.top : CutProgram 0)))
      (by rfl) (.literal _ _)
  | .app f a => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := replaceBinary 3) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact .node (.literal _ _) (.node
      (.recur (.triple (.var _ _) (.var _ _) (.var _ _)) (replaceProgram_executes position x f))
      (.recur (.triple (.var _ _) (.var _ _) (.var _ _)) (replaceProgram_executes position x a)))
  | .join f a => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := replaceBinary 4) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact .node (.literal _ _) (.node
      (.recur (.triple (.var _ _) (.var _ _) (.var _ _)) (replaceProgram_executes position x f))
      (.recur (.triple (.var _ _) (.var _ _) (.var _ _)) (replaceProgram_executes position x a)))
  | .lam b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _)
      (selected := .node (.literal (TreeCode.nat 5)) (.recur
        (triple (.node .leaf (.var 5)) (.invoke raiseProgram (.node .leaf (.var 3))) (.var 0)))) (by rfl)
    rw [CutProgram.subst, CutProgram.lift_replaceSub]
    have hr := raiseProgram_executes 0 x
    rw [CutProgram.raiseRen_zero] at hr
    exact .node (.literal _ _) (.recur
      (.triple (.node (.leaf _) (.var _ _)) (.invoke (.node (.leaf _) (.var _ _)) hr) (.var _ _))
      (replaceProgram_executes position.succ (x.rename Fin.succ) b))
  | .kon b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _)
      (selected := .node (.literal (TreeCode.nat 6)) (.recur (triple (.var 5) (.var 3) (.var 0)))) (by rfl)
    exact .node (.literal _ _) (.recur (.triple (.var _ _) (.var _ _) (.var _ _))
      (replaceProgram_executes position x b))
  | .cut p b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := replaceCut) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact .node (.literal _ _) (.node (.var _ _)
      (.recur (.triple (.var _ _) (.var _ _) (.var _ _)) (replaceProgram_executes position x b)))

theorem betaProgram_executes {n : Nat} (x : CutProgram n) (body : CutProgram (n + 1)) :
    Eval replaceProgram (fun _ => .node .leaf (.node (TreeCode.program x) (TreeCode.program body))) replaceProgram
      (TreeCode.program (body.substZero x)) := by
  rw [CutProgram.substZero, ← CutProgram.replaceSub_zero]
  exact replaceProgram_executes 0 x body

end TreeExpr
end Hstar
