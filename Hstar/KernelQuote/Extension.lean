module

public import Hstar.KernelQuote.Gate
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.SetLike

/-! # Compiling monotone operations on selected answers -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ◇ " => Observation.Behavior.app

local notation "BOT" => Term.bottom

namespace Table
variable {n m : Nat}

abbrev Bits (n : Nat) := Fin n → Bool

def Included (p q : Bits n) : Prop := ∀ i, p i = true → q i = true

def guard (p : Bits n) (v : Term) :=
  gate v ((List.finRange n).filter p)

theorem guard_le (p q : Bits n) (v : Term) (z : Behavior) :
    val (guard p v) ◇ val (code q) ≤ z ↔ (Included p q → val v ≤ z) := by
  have h : (∀ i ∈ (List.finRange n).filter p, q i = true) ↔ Included p q := by
    simp [Included]
  unfold guard
  by_cases k : Included p q
  · rw [gate_on _ _ _ (h.mpr k)]
    simp [k]
  rw [gate_off _ _ _ (h.not.mpr k)]
  simp [k]

variable {α : Type} (p : α → Bits n) (v : α → Term)

/-- Compile a table of positive triggers. Only sample rows need to be listed. -/
def emit : List α → Term
  | [] => BOT
  | a :: as => merge (guard (p a) (v a)) (emit as)

theorem emit_le (as : List α) (q : Bits n) (z : Behavior) :
    val (emit p v as) ◇ val (code q) ≤ z ↔
      ∀ a ∈ as, Included (p a) q → val (v a) ≤ z := by
  induction as with
  | nil => simp [emit,denote_bottom,bot_apply]
  | cons a as ih => simp [emit,merge_value,sup_app,sup_le_iff,guard_le,ih]

def Preserves := ∀ a b, Included (p a) (p b) → val (v a) ≤ val (v b)

theorem emit_exact (h : Preserves p v) (as : List α) (a : α)
    (cover : ∃ b ∈ as, p b = p a) :
    val (emit p v as) ◇ val (code (p a)) = val (v a) := by
  apply le_antisymm
  · rw [emit_le]
    exact fun b _ k => h b a k
  obtain ⟨b,e,k⟩ := cover
  have j : Included (p a) (p b) := by rw [k]; exact fun _ => id
  exact (h a b j).trans ((emit_le p v as (p a) _).mp le_rfl b e
    (by rw [k]; exact fun _ => id))

end Table

end Hstar.KernelQuote
