module

public import Hstar.Oracle.RelabelDepth

/-! # The finite-coordinate lower bound is attained by a clamped shift -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
open DataTerms (value value_app)

variable {n d : ℕ}

def nextPos (i : Fin n) : Fin n := ⟨min (i.val + 1) (n - 1),by omega⟩

def filled (n j : ℕ) (i : Fin n) := if i.val < j then TOP else BOT

theorem filled_step {j : ℕ} (b : j < n) (i : Fin n) :
    filled n j (nextPos i) = filled n (j - 1) i := by
  simp only [filled,nextPos]
  simp only [show min (i.val + 1) (n - 1) < j ↔ i.val < j - 1 by omega]

theorem lower_iff :
    (∃ r : (Fin n → Completion) → Fin n → Completion, Uniform r ∧ Chain r d) ↔ d + 1 ≤ n := by
  refine ⟨fun ⟨_,u,h⟩ => minimum u h,?_⟩
  intro h
  refine ⟨fun x i => x (nextPos i),selection.mpr ⟨nextPos,fun _ _ => rfl⟩,
    filled n,?_,fun j b => funext (filled_step (by omega : j < n))⟩
  intro v
  have k := congrFun v ⟨0,by omega⟩
  exact Behavior.bot_ne_top (embedding.injective k.symm)

end Hstar.Observation.Completion.Relabel
