module

public import Hstar.KernelQuote.Selectors
import Hstar.Eta.Projections

/-! # A join of selectors acts as a finite set of answers -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Development (spine)
local notation "BOT" => Term.bottom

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
