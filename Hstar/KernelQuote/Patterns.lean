module

public import Hstar.KernelQuote.Signed
import Hstar.KernelQuote.Reindex

/-! # Every finite pattern set compiles to one ordinary negative comparison -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

namespace Table
variable {n m : Nat}

/-- One output projection per listed positive pattern. -/
def lower (a : Fin m → Bits n) := emit a projection (List.finRange m)

def excess (a : Fin m → Bits n) (k : Fin n) : Bits m := fun t => !(a t k)

def upper (a : Fin m → Bits n) := unionMap (excess a)

def fits (a : Fin m → Bits n) (p : Bits n) : Bits m :=
  fun t => (List.finRange n).all (fun k => !(a t k) || p k)

theorem fits_iff (a : Fin m → Bits n) (p : Bits n) (t : Fin m) :
    fits a p t = true ↔ Included (a t) p := by
  simp only [fits,List.all_eq_true,List.mem_finRange,true_implies,Included]
  apply forall_congr'
  intro k
  cases a t k <;> simp

theorem lower_value (a : Fin m → Bits n) (p : Bits n) :
    val (lower a) ◇ val (code p) = val (code (fits a p)) := by
  have h (z : Behavior) :
      val (lower a) ◇ val (code p) ≤ z ↔ val (code (fits a p)) ≤ z := by
    simp only [lower,emit_le,List.mem_finRange,true_implies,code_bound,fits_iff]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem pattern {s : Bundle} (i : basis ⊆ s) (j : Certified s)
    (a : Fin m → Bits n) (p : Bits n) :
    Proves s (.nle (lower a ▹ code p) (upper a ▹ code p)) ↔ ∃ t, a t = p := by
  rw [upper,signed i j (excess a) p (lower a ▹ code p) (fits a p) (lower_value a p)]
  simp only [fits_iff,excess]
  apply exists_congr
  intro t
  constructor
  · rintro ⟨h,k⟩
    funext l
    have r := h l
    have u := k l
    cases e : a t l <;> cases d : p l <;> simp_all
  intro h
  simp [h,Included]

def compareList (l : List (Bits n)) (x : Term) : Claim :=
  .nle (lower l.get ▹ x) (upper l.get ▹ x)

theorem compareList_iff {s : Bundle} (i : basis ⊆ s) (j : Certified s)
    (l : List (Bits n)) (p : Bits n) : Proves s (compareList l (code p)) ↔ p ∈ l := by
  rw [compareList,pattern i j,List.mem_iff_get]

end Table

end Hstar.KernelQuote
