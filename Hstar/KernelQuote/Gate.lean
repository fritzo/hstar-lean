module

public import Hstar.KernelQuote.Dispatch
import Hstar.KernelQuote.Literal

/-! # Conjunction tests for a set of required selectors -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

local notation "BOT" => Term.bottom

namespace Table
variable {n m : Nat}

/-- Abstract a fixed list of arguments over its function. -/
def feed : List Term → Term
  | [] => .identity
  | x :: xs => (feed xs).comp (.s ▹ .identity ▹ (.k ▹ x))

theorem feed_apply (xs : List Term) (p : Term) :
    val (feed xs) ◇ val p = val (Development.spine p xs) := by
  induction xs generalizing p with
  | nil => exact Algebra.identity_apply _
  | cons x xs ih =>
    have h : val (.s ▹ .identity ▹ (.k ▹ x)) ◇ val p = val (p ▹ x) := by
      change Algebra.app (Algebra.app (Algebra.app (val .s) (val .identity))
        (Algebra.app (val .k) (val x))) (val p) = _
      rw [Algebra.s_apply,Algebra.identity_apply,Algebra.k_apply]
      rfl
    rw [feed]
    change Algebra.app (Algebra.comp (val (feed xs))
      (val (.s ▹ .identity ▹ (.k ▹ x)))) (val p) = _
    rw [Algebra.comp_apply]
    change val (feed xs) ◇ (val (.s ▹ .identity ▹ (.k ▹ x)) ◇ val p) = _
    rw [h]
    exact ih _

def probe (i : Fin n) :=
  feed (List.ofFn fun j => if j = i then .identity else BOT)

theorem probe_on (p : Fin n → Bool) (i : Fin n) (h : p i = true) :
    val (probe i) ◇ val (code p) = val .identity := by
  rw [probe,feed_apply]
  apply le_antisymm
  · rw [← dispatch,dispatch_le]
    intro j _
    split
    · exact le_rfl
    rw [denote_bottom]
    exact bot_le
  rw [← dispatch]
  have k := (dispatch_le p (fun j => if j = i then .identity else BOT) _).mp le_rfl i h
  rwa [ite_eq_left rfl] at k

theorem probe_off (p : Fin n → Bool) (i : Fin n) (h : p i ≠ true) :
    val (probe i) ◇ val (code p) = ⊥ := by
  rw [probe,feed_apply]
  exact not_not.mp ((bit p i).not.mpr h)

def gate (v : Term) : List (Fin n) → Term
  | [] => .k ▹ v
  | i :: is => .s ▹ probe i ▹ gate v is

theorem gate_step (v : Term) (i : Fin n) (is : List (Fin n)) (x : Behavior) :
    val (gate v (i :: is)) ◇ x =
      (val (probe i) ◇ x) ◇ (val (gate v is) ◇ x) :=
  Algebra.s_apply (val (probe i)) (val (gate v is)) x

theorem gate_on (v : Term) (p : Fin n → Bool) (is : List (Fin n))
    (h : ∀ i ∈ is, p i = true) : val (gate v is) ◇ val (code p) = val v := by
  induction is with
  | nil => exact Algebra.k_apply (val v) (val (code p))
  | cons i is ih =>
    rw [gate_step,probe_on p i (h i (.head _)),ih (fun j k => h j (.tail _ k))]
    exact Algebra.identity_apply _

theorem gate_off (v : Term) (p : Fin n → Bool) (is : List (Fin n))
    (h : ¬ ∀ i ∈ is, p i = true) : val (gate v is) ◇ val (code p) = ⊥ := by
  induction is with
  | nil => simp at h
  | cons i is ih =>
    rw [gate_step]
    by_cases k : p i = true
    · rw [probe_on p i k,ih (by simpa [k] using h)]
      exact Algebra.identity_apply (⊥ : Behavior)
    rw [probe_off p i k,bot_apply]

end Table

end Hstar.KernelQuote
