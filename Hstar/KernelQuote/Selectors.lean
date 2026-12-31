module

public import Hstar.Oracle.SpineSK
public import Hstar.Head.Readback
import Hstar.TupleProbe

/-! # Literal projections for a finite list of questions -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation (selector selector_apply)
open Development (spine)
local notation "BOT" => Term.bottom

namespace Table

variable {n : Nat}

def projection (i : Fin n) : Term :=
  if n = 1 then .identity
  else if n = 2 then if i.val = 0 then .k else .k ▹ .identity
  else (Expr.var i.rev : Expr (Fin n)).abstractAll

theorem projection_apply (i : Fin n) (x : Fin n → Behavior) :
    applyList (val (projection i)) (List.ofFn x) = x i := by
  by_cases k : n = 1
  · subst n
    have e : i = 0 := Fin.ext (by omega)
    subst i
    rw [projection,ite_eq_left rfl,List.ofFn_succ,List.ofFn_zero,applyList,applyList]
    exact Algebra.identity_apply _
  by_cases h : n = 2
  · subst n
    rw [projection,ite_eq_right k,ite_eq_left rfl,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    by_cases h : i.val = 0
    · have e : i = 0 := Fin.ext h
      subst i
      rw [ite_eq_left h,applyList,applyList,applyList,k_apply]
    have e : i = 1 := Fin.ext (by simp; omega)
    subst i
    rw [ite_eq_right h,applyList,applyList,applyList]
    change val .k ◇ val .identity ◇ x 0 ◇ x 1 = _
    rw [k_apply]
    exact Algebra.identity_apply _
  rw [projection,ite_eq_right k,ite_eq_right h]
  simpa [selector] using selector_apply i (List.ofFn x) (List.length_ofFn ..)

theorem spine_value (f : Term) (xs : List Term) :
    val (spine f xs) = applyList (val f) (xs.map val) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,applyList]
    exact ih (f ▹ x)

/-- Avoid building redundant joins with the empty program. -/
def merge (a b : Term) : Term :=
  if a = BOT then b else if b = BOT then a else a.join b

theorem merge_value (x y : Term) : val (merge x y) = val x ⊔ val y := by
  unfold merge
  split
  · subst x
    rw [denote_bottom,sup_eq_right.mpr bot_le]
  split
  · subst y
    rw [denote_bottom,sup_eq_left.mpr bot_le]
  exact j_apply _ _

end Table

end Hstar.KernelQuote
