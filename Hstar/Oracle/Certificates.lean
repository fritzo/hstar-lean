module

public import Hstar.Oracle.CombinedInduction
public import Hstar.Oracle.Induction
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # The order of certificates

Binary failure tests are dual to bounds. A mixed induction problem has
a greatest certificate, computed by taking the annihilator of its least
solution. The accessible part of an additive transition gives an exact
fixed point on the test side.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

theorem annihilator_le_iff {x y : Completion} :
    annihilator x ≤ annihilator y ↔ y ≤ x := by
  rw [le_annihilator_iff, annihilator_apply_eq_bot]

/-- The greatest input where a binary additive test vanishes recovers its bound. -/
theorem Additive.eq_annihilator {h : Completion} (hh : Additive h)
    (binary : ∀ y, app h y = BOT ∨ app h y = TOP) :
    h = annihilator (ruleStep Set.univ h BOT) := by
  apply ext_app
  intro y
  rcases binary y with hb | ht
  · exact hb.trans (annihilator_apply_of_le ((hh.adjunction _ _).mp hb.le)).symm
  refine ht.trans (annihilator_apply_of_not_le ?_).symm
  intro hy
  exact Behavior.bot_ne_top (embedding.injective
    ((le_antisymm ((hh.adjunction _ _).mpr hy) (embed_bot_le _)).symm.trans ht))

/-- Intersecting two bounds takes the join of their failure tests. -/
theorem annihilator_inf (x y : Completion) :
    annihilator (x ⊓ y) = annihilator x ⊔ annihilator y := by
  refine le_antisymm (le_of_app_le fun z => ?_)
    (sup_le (annihilator_le_iff.mpr inf_le_left) (annihilator_le_iff.mpr inf_le_right))
  rw [sup_app]
  by_cases hx : z ≤ x
  · by_cases hy : z ≤ y
    · rw [annihilator_apply_of_le (le_inf hx hy)]
      exact embed_bot_le _
    rw [annihilator_apply_of_not_le hy]
    exact (le_embed_top _).trans le_sup_right
  rw [annihilator_apply_of_not_le hx]
  exact (le_embed_top _).trans le_sup_left

/-- Composition pulls failure tests back along an additive map. -/
theorem Additive.pullback {f : Completion} (hf : Additive f) (x : Completion) :
    comp (annihilator x) f = annihilator (ruleStep Set.univ f x) := by
  apply ext_app
  intro y
  rw [comp_apply]
  by_cases h : app f y ≤ x
  · rw [annihilator_apply_of_le h, annihilator_apply_of_le ((hf.adjunction _ _).mp h)]
  rw [annihilator_apply_of_not_le h, annihilator_apply_of_not_le (mt (hf.adjunction _ _).mpr h)]

/-- No additivity assumptions on either transition. -/
theorem greatest_certificate (f a : Completion) :
    IsGreatest {h | Additive h ∧ comp h a ≤ h ∧ h ≤ comp h f}
      (annihilator (mixedSup f a)) := by
  refine ⟨⟨annihilator_additive _, ?_, ?_⟩, fun h hh => ?_⟩
  · rw [le_annihilator_iff, comp_apply]
    exact annihilator_apply_of_le (map_closure_le _ _)
  · apply le_of_app_le
    intro y
    rw [comp_apply]
    by_cases hy : app f y ≤ mixedSup f a
    · rw [annihilator_apply_of_le (mixedSup_closed hy)]
      exact embed_bot_le _
    rw [annihilator_apply_of_not_le hy]
    exact le_embed_top _
  · exact le_annihilator_iff.mpr ((mixedSup_test_iff _ _ _).mp le_rfl h hh.1 hh.2.1 hh.2.2)

/-- The greatest persistent additive test is a fixed point. -/
theorem Additive.greatest_fixed_test {f : Completion} (hf : Additive f) :
    IsGreatest {h | Additive h ∧ comp h f = h}
      (annihilator (inductiveSup Set.univ f)) := by
  refine ⟨⟨annihilator_additive _, ?_⟩, fun h hh => ?_⟩
  · rw [hf.pullback]
    congr 1
    exact le_antisymm (ruleStep_le.mpr fun y _ hy => (hf.reflect_identity _).mpr hy)
      ((hf.adjunction _ _).mp ((hf.reflect_identity _).mp le_rfl))
  · exact le_annihilator_iff.mpr ((inductiveSup_test_iff _ _).mp le_rfl h hh.1 hh.2.ge)

end Hstar.Observation.Completion
