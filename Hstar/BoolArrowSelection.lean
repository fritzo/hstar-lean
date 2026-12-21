module

public import Hstar.SeparatedFamily
import Mathlib.Logic.Equiv.Fin.Basic
import Hstar.ChainSelection

/-! # Sharp selection for functions on Booleans -/

@[expose] public noncomputable section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector

/-- The choice of two outputs embeds the product order in the arrow.
Use the cast on both sides so that the separators are closed. -/
def boolBranch (a u v : Behavior) : Behavior :=
  app (arrow boolCast a) (Algebra.comp (evalAt v) (evalAt u))

theorem boolBranch_apply (a u v x : Behavior) :
    app (boolBranch a u v) x = app a (app (app (app boolCast x) u) v) := by
  rw [boolBranch, arrow_apply, Behavior.comp_apply, evalAt_apply, evalAt_apply]

theorem boolBranch_le_iff {a u v w z : Behavior} (ha : IsClosure a)
    (hw : app a w = w) (hz : app a z = z) :
    boolBranch a u v ≤ boolBranch a w z ↔ u ≤ w ∧ v ≤ z := by
  constructor
  · intro h
    have hk := app_mono h (le_refl K)
    have hf := app_mono h (le_refl F)
    rw [boolBranch_apply, boolBranch_apply, boolCast_k, k_apply, k_apply, hw] at hk
    rw [boolBranch_apply, boolBranch_apply, boolCast_false, falseSelector_apply,
      falseSelector_apply, hz] at hf
    exact ⟨(ha.extensive _).trans hk, (ha.extensive _).trans hf⟩
  · rintro ⟨hu, hv⟩
    apply le_of_app_le
    intro x
    rw [boolBranch_apply, boolBranch_apply]
    exact app_mono le_rfl (app_mono (app_mono le_rfl hu) hv)

theorem SeparatedFamily.boolArrow {a : Behavior} {k : Nat} (s : SeparatedFamily k a)
    (ha : IsClosure a) : SeparatedFamily (k + k) (arrow boolCast a) := by
  obtain ⟨v, y, hy, hv⟩ := s
  let f : Fin k ⊕ Fin k → Behavior := Sum.elim (fun i => boolBranch a (v i) ⊥)
    (fun i => boolBranch a ⊥ (v i))
  let g : Fin k ⊕ Fin k → Behavior := Sum.elim (fun i => boolBranch a (y i) TOP)
    (fun i => boolBranch a TOP (y i))
  have ht : app a TOP = TOP := le_antisymm _root_.le_top (ha.extensive _)
  have hc : IsClosure boolCast := closure_boolCast
  have hg (i) : app (arrow boolCast a) (g i) = g i := by
    cases i <;> exact (hc.arrow ha).idempotent _
  have hf (i j) : f i ≤ g j ↔ i ≠ j := by
    cases i <;> cases j <;> simp [f, g, boolBranch_le_iff ha (hy _) ht,
      boolBranch_le_iff ha ht (hy _), hv]
  exact ⟨f ∘ finSumFinEquiv.symm, g ∘ finSumFinEquiv.symm, fun _ => hg _,
    fun i j => (hf _ _).trans (not_congr finSumFinEquiv.symm.injective.eq_iff)⟩

theorem boolArrow_selection_iff (k : Nat) :
    SelectionBound k (arrow boolCast boolCast) ↔ 4 ≤ k :=
  ⟨(SeparatedFamily.bool.boolArrow closure_boolCast).lower, boolArrow_selection.mono⟩

end Hstar.TypeConstruction
