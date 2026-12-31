module

public import Hstar.KernelQuote.Literal
import Hstar.KernelQuote.Convergence

/-! # Application alone transports a literal answer set to a new selection -/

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

/-- A target slot reads a chosen source slot. Slots may repeat or be dropped. -/
def reindex (r : Fin m → Fin n) (x : Term) : Term :=
  dispatch x (fun i => code fun j => decide (r j = i))

theorem code_bound (p : Fin n → Bool) (z : Behavior) :
    val (code p) ≤ z ↔ ∀ i, p i = true → val (projection i) ≤ z := by
  simpa only [code,applyList,List.mem_finRange,true_implies] using
    choices_le p projection (List.finRange n) [] z

theorem permute (p : Fin n → Bool) (r : Fin m → Fin n) :
    val (reindex r (code p)) = val (code (p ∘ r)) := by
  suffices h : ∀ z : Behavior, val (reindex r (code p)) ≤ z ↔
      val (code (p ∘ r)) ≤ z from le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  intro z
  rw [reindex,dispatch_le,code_bound]
  simp only [code_bound,decide_eq_true_eq,Function.comp_apply]
  constructor
  · intro h j a
    exact h (r j) a j rfl
  rintro h _ a j rfl
  exact h j a

theorem apply_equal {x y : Term} (xs : Fin n → Term) (h : val x = val y) :
    val (dispatch x xs) = val (dispatch y xs) := by
  rw [dispatch,dispatch,spine_value,spine_value,h]

theorem read_equal {x y : Term} (k : Fin n) (h : val x = val y) :
    val (read x k) = val (read y k) := apply_equal _ h

theorem reindexed {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    (p : Fin n → Bool) (r : Fin m → Fin n) (k : Fin m) :
    Proves s (.nle (read (reindex r (code p)) k) BOT) ↔ p (r k) = true := by
  rw [Head.exact i j,read_equal _ (permute p r),bit]
  rfl

end Table

end Hstar.KernelQuote
