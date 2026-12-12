module

public import Hstar.Oracle.CompletedApplication
public import Hstar.TestingLogic
public import Hstar.Bool
import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Order.Preorder.Finite

/-! # Finite casts in the completed model -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Behavior TestingLogic

local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

/-- Directedness forces a finite range to attain its supremum. -/
theorem app_of_finite_range (f : Behavior) (hf : (Set.range (Behavior.app f)).Finite)
    (X : Completion) : ∃ x : Below X, app (embed f) X = embed (Behavior.app f x.val) := by
  let g := fun x : Below X => Behavior.app f x.val
  have hg : (Set.range g).Finite := hf.subset (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩)
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hg.exists_maximal (Set.range_nonempty g)
  refine ⟨x, le_antisymm ?_ (embed_app_le le_rfl x.property)⟩
  refine iSup_le fun u => iSup_le fun y => (embed_le_iff _ _).mpr ?_
  obtain ⟨z, hxz, hyz⟩ := below_directed X x y
  exact (app_mono ((embed_le_iff _ _).mp u.property) hyz).trans
    (hx (Set.mem_range_self z) (app_mono le_rfl hxz))

theorem fixed_of_finite_range {f : Behavior} (hf : (Set.range (Behavior.app f)).Finite)
    (X : Completion) :
    app (embed f) X = X ↔ ∃ x : Behavior, X = embed x ∧ Behavior.app f x = x := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := app_of_finite_range f hf X
    rw [h] at hy
    refine ⟨_, hy, ?_⟩
    rw [hy, app_embed] at h
    exact le_antisymm ((embed_le_iff _ _).mp h.le) ((embed_le_iff _ _).mp h.ge)
  · rintro ⟨x, rfl, hx⟩
    rw [app_embed, hx]

theorem semi_fixed_iff (X : Completion) :
    app (embed rawSemi) X = X ↔ ∃ x, X = embed x ∧ IsSemi x := by
  have hf : (Set.range (Behavior.app rawSemi)).Finite := by
    refine (show Set.Finite ({⊥, Algebra.denote .identity, TOP} : Set Behavior) by simp).subset ?_
    rintro _ ⟨x, rfl⟩
    exact isSemi_rawSemi x
  simp only [fixed_of_finite_range hf, rawSemi_fixed_iff]

theorem bool_fixed_iff (X : Completion) :
    app (embed boolCast) X = X ↔
      ∃ x, X = embed x ∧ (x = ⊥ ∨ x = K ∨ x = falseSelector ∨ x = TOP) := by
  have hf : (Set.range (Behavior.app boolCast)).Finite := by
    refine (show Set.Finite ({⊥, K, falseSelector, TOP} : Set Behavior) by simp).subset ?_
    rintro _ ⟨x, rfl⟩
    exact (boolCast_fixed_iff _).mp (boolCast_idempotent x)
  simp only [fixed_of_finite_range hf, boolCast_fixed_iff]

end Hstar.Observation.Completion
