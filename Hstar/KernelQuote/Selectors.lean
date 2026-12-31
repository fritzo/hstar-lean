module

public import Hstar.Head.Readback
public import Hstar.Oracle.SpineSK
import Hstar.Eta.Projections
import Hstar.TupleProbe

/-! # Literal projections and finite sets of answers -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open Observation (selector selector_apply)
local notation "BOT" => Term.bottom

/-! ## Literal projections for a finite list of questions -/

section
open Development (spine)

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
end

/-! ## Reduction certificates for the literal selectors -/

section
open Development

namespace Table
variable {n : Nat}

theorem substitute_rename {α β : Type} (f : α → β) (env : β → Term) (t : Expr α) :
    Expr.eval env (t.rename f) = Expr.eval (env ∘ f) t := by
  induction t <;> simp [Expr.eval,Expr.rename, *]

theorem abstract_reduce (b : Expr (Fin n)) (env : Fin n → Term) :
    Reduces (spine b.abstractAll (List.ofFn env).reverse) (Expr.eval env b) := by
  induction n with
  | zero =>
    rw [Expr.abstractAll,List.ofFn_zero,List.reverse_nil,Expr.close,substitute_rename]
    have e : Empty.elim ∘ (Fin.elim0 : Fin 0 → Empty) = env := by
      funext i
      exact Fin.elim0 i
    rw [e]
    exact .refl
  | succ n ih =>
    let t := b.rename (Fin.cases none some)
    rw [List.ofFn_succ,List.reverse_cons,spine,List.foldl_append]
    have a := ih t.abstract (fun i => env i.succ)
    refine (a.app_left (env 0)).trans ?_
    have d := Expr.abstract_apply t (fun i => env i.succ) (env 0)
    unfold t at d
    rw [substitute_rename] at d
    have k : Expr.extend (fun i => env i.succ) (env 0) ∘ Fin.cases none some = env := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rwa [k] at d

theorem projection_reduce (i : Fin n) (xs : Fin n → Term) :
    Reduces (spine (projection i) (List.ofFn xs)) (xs i) := by
  by_cases k : n = 1
  · subst n
    have e : i = 0 := Fin.ext (by omega)
    subst i
    rw [projection,ite_eq_left rfl,List.ofFn_succ,List.ofFn_zero]
    exact identity_apply _
  by_cases h : n = 2
  · subst n
    rw [projection,ite_eq_right k,ite_eq_left rfl,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    by_cases h : i.val = 0
    · have e : i = 0 := Fin.ext h
      subst i
      rw [ite_eq_left h]
      exact .single (.k _ _)
    have e : i = 1 := Fin.ext (by simp; omega)
    subst i
    rw [ite_eq_right h]
    exact .head (.app_left (.k _ _) _) (identity_apply _)
  rw [projection,ite_eq_right k,ite_eq_right h]
  have e : (List.ofFn fun j : Fin n => xs j.rev).reverse = List.ofFn xs := by
    apply List.ext_getElem
    · simp
    intro j _ hj
    rw [List.length_ofFn] at hj
    simp only [List.getElem_reverse,List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  have d := abstract_reduce (.var i.rev) (fun j => xs j.rev)
  simpa [e,Expr.eval] using d

end Table
end

/-! ## A join of selectors acts as a finite set of answers -/

open Development (spine)

namespace Table
variable {n : Nat}

/-- Select any subset of program values. -/
def choices (p : Fin n → Bool) (v : Fin n → Term) : List (Fin n) → Term
  | [] => BOT
  | i :: is => if p i then merge (v i) (choices p v is) else choices p v is

theorem choices_le (p : Fin n → Bool) (v : Fin n → Term) (is : List (Fin n))
    (xs : List Behavior) (z : Behavior) :
    applyList (val (choices p v is)) xs ≤ z ↔
      ∀ i ∈ is, p i = true → applyList (val (v i)) xs ≤ z := by
  induction is with
  | nil => simp [choices,denote_bottom,applyList_bot]
  | cons i is ih =>
    cases h : p i <;> simp [choices,h,merge_value,applyList_sup,sup_le_iff,ih]

def code (p : Fin n → Bool) := choices p projection (List.finRange n)

theorem code_le (p : Fin n → Bool) (xs : Fin n → Behavior) (z : Behavior) :
    applyList (val (code p)) (List.ofFn xs) ≤ z ↔ ∀ i, p i = true → xs i ≤ z := by
  simp only [code,choices_le,projection_apply,List.mem_finRange,true_implies]

def dispatch (p : Term) (xs : Fin n → Term) := spine p (List.ofFn xs)

theorem dispatch_le (p : Fin n → Bool) (xs : Fin n → Term) (z : Behavior) :
    val (dispatch (code p) xs) ≤ z ↔ ∀ i, p i = true → val (xs i) ≤ z := by
  rw [dispatch,spine_value,List.map_ofFn,code_le]
  rfl

end Table

end Hstar.KernelQuote
