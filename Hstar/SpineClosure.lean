module

public import Hstar.TestableNat
public import Hstar.FixedPointUniqueness
import Hstar.NatDegree
import Hstar.InfiniteSuccessor
import Hstar.SelectionData

/-! # Scott naturals above the infinite successor spine -/

@[expose] public noncomputable section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "SUC" => (Algebra.denote Term.inr : Behavior)

/-- Require the infinite successor spine as a lower bound on the natural cast. -/
def spineCast : Behavior :=
  intersection natType (app (Algebra.denote .k) (fixed SUC))

theorem spineCast_closed : closure spineCast = spineCast :=
  closure_intersection _ _

private theorem spine_fixed (x : Behavior) :
    app spineCast x = x ↔ app natType x = x ∧ fixed SUC ≤ x := by
  rw [spineCast, intersection_fixed_iff, k_apply]
  exact and_congr_left fun _ => ⟨fun h => le_antisymm h (natType_isClosure.extensive x),
    fun h => h.le⟩

private theorem spine_step {x : Behavior} (hx : app spineCast x = x) (hn : x ≠ TOP) :
    ∃ y, x = inr y ∧ app spineCast y = y := by
  obtain ⟨hc, hl⟩ := (spine_fixed x).mp hx
  rw [fixed_unfold] at hl
  change inr (fixed SUC) ≤ x at hl
  have ht := app_mono (app_mono hl (le_refl (⊥ : Behavior))) (le_refl TOP)
  rcases (natType_fixed_iff x).mp hc with h | rfl | rfl | ⟨y, rfl, hy⟩
  · exact (hn h).elim
  · simp [inr_apply, top_apply, bot_apply] at ht
  · simp [inr_apply, top_apply, k_apply] at ht
  exact ⟨y, rfl, (spine_fixed _).mpr ⟨hy, SelectionBound.inr_reflect _ _ hl⟩⟩

theorem spineCast_fixed_iff (x : Behavior) :
    app spineCast x = x ↔ x = fixed SUC ∨ ∃ n, x = unfoldFromTop SUC n := by
  constructor
  · intro hx
    by_cases h : ∃ n, x = unfoldFromTop SUC n
    · exact .inr h
    refine .inl (le_antisymm (le_infinite_successor x ?_) ((spine_fixed x).mp hx).2)
    intro n
    induction n generalizing x with
    | zero => exact _root_.le_top
    | succ n ih =>
      obtain ⟨y, rfl, hy⟩ := spine_step hx (fun e => h ⟨0, e⟩)
      refine app_mono le_rfl (ih y hy ?_)
      rintro ⟨m, rfl⟩
      exact h ⟨m + 1, rfl⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact (spine_fixed _).mpr ⟨natLimit_closed, le_rfl⟩
    rw [spine_fixed]
    induction n with
    | zero => exact ⟨(natType_fixed_iff _).mpr (.inl rfl), _root_.le_top⟩
    | succ n ih =>
      exact ⟨(natType_fixed_iff _).mpr (.inr (.inr (.inr ⟨_, rfl, ih.1⟩))),
        (fixed_unfold SUC).trans_le (app_mono le_rfl ih.2)⟩

theorem spine_strictAnti : StrictAnti (unfoldFromTop SUC) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  induction n with
  | zero =>
    refine lt_of_le_not_ge _root_.le_top ?_
    change ¬ TOP ≤ inr TOP
    intro h
    have ht := app_mono (app_mono h (le_refl (⊥ : Behavior))) (le_refl (⊥ : Behavior))
    simp [top_apply, inr_apply, bot_apply] at ht
  | succ n ih =>
    exact lt_of_le_not_ge (app_mono le_rfl ih.le)
      (fun h => ih.not_ge (SelectionBound.inr_reflect _ _ h))

end Hstar.TypeConstruction
