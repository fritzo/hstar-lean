module

import Hstar.Oracle.CompletedInduction
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.Residual
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.Induction

/-! # Combining induction rules

Close under one rule between steps of another. The inner closure may
also be used in the premise of a semantic induction rule.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

private theorem unfold_Y (f : Completion) : app Y f = app f (app Y f) := by
  approximate_completion
  simp only [Behavior.leastFixedPoint_apply]
  exact Behavior.fixed_unfold _

/-- Any observation decreasing along f takes its initial value at Y f.
This unseeded case requires neither strictness nor preservation of joins. -/
theorem observe_Y {a f : Completion} (h : comp a f ≤ a) :
    app a (app Y f) = app a BOT := by
  refine le_antisymm (app_Y_le fun n => ?_) (app_mono le_rfl (embed_bot_le _))
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iter, ← comp_apply]
    exact (app_mono h le_rfl).trans ih

/-- Saturate one family of rules between steps of the other. -/
theorem Y_sup (f g : Completion) : app Y (f ⊔ g) = app Y (comp (app V f) g) := by
  have h := (unfold_Y (comp (app V f) g)).ge
  rw [comp_apply] at h
  apply le_antisymm
  · apply Y_le
    rw [sup_app]
    refine sup_le ?_ ((le_closure _ _).trans h)
    exact (app_mono le_rfl (unfold_Y _).le).trans (by
      rw [comp_apply]
      exact (map_closure_le _ _).trans h)
  · have k := (unfold_Y (f ⊔ g)).ge
    rw [sup_app, sup_le_iff] at k
    apply Y_le
    rw [comp_apply]
    exact closure_le k.2 k.1

/-- The seeded version works even when neither function preserves joins. -/
theorem intersection_split (f g : Completion) :
    app (app P f) g = comp (app V f) (app V (comp g (app V f))) := by
  rw [intersection_apply]
  apply ext_app
  intro x
  rw [comp_apply]
  apply le_antisymm
  · refine closure_le ((le_closure _ _).trans (le_closure _ _)) ?_
    rw [sup_app]
    have h := map_closure_le (comp g (app V f)) x
    rw [comp_apply] at h
    exact sup_le (map_closure_le _ _) (h.trans (le_closure _ _))
  · have h := map_closure_le (f ⊔ g) x
    rw [sup_app, sup_le_iff] at h
    refine closure_le (closure_le (le_closure _ _) ?_) h.1
    rw [comp_apply, closure_fixed h.1]
    exact h.2

/-- A closed image absorbs postcomposition by the closure. -/
theorem closure_comp_absorb {f a : Completion} (h : comp f a ≤ a) :
    comp (app V f) a = a := by
  apply ext_app
  intro x
  rw [comp_apply]
  exact closure_fixed ((comp_apply _ _ _).ge.trans (app_mono h le_rfl))

/-- An invariant observation absorbs precomposition by the closure.
There is no strictness requirement. -/
theorem comp_closure_absorb {a f : Completion}
    (ha : ∀ x y, app a (x ⊔ y) = app a x ⊔ app a y) (h : comp a f ≤ a) :
    comp a (app V f) = a := by
  apply ext_app
  intro x
  rw [comp_apply]
  refine le_antisymm ?_ (app_mono le_rfl (le_closure _ _))
  let step := comp (app (embed (Algebra.denote .j)) x) f
  have he : app (app V f) x = app Y step := by
    unfold step
    approximate_completion
    rw [Behavior.leastFixedPoint_apply]
    exact Behavior.closure_apply _ _
  rw [he]
  apply app_Y_le
  intro n
  induction n with
  | zero => exact app_mono le_rfl (embed_bot_le _)
  | succ n ih =>
    unfold step
    rw [iter, comp_apply, j_apply, ha, ← comp_apply a f]
    exact sup_le le_rfl ((app_mono h le_rfl).trans ih)

/-- Combine backward induction along f with forward closure under a. -/
def mixedSup (f a : Completion) : Completion :=
  app (app V a) (covariantSup f (app V a))

theorem mixedSup_closed {f a y : Completion} (h : app f y ≤ mixedSup f a) :
    y ≤ mixedSup f a :=
  (covariantSup_closed h).trans (le_closure _ _)

theorem mixedSup_le {f a z : Completion} (back : ∀ y, app f y ≤ z → y ≤ z)
    (forward : app a z ≤ z) : mixedSup f a ≤ z := by
  apply closure_le _ forward
  apply sInf_le
  intro y hy
  rw [closure_fixed forward] at hy
  exact back y hy

/-- A single test must persist backwards and be invariant forwards. -/
theorem mixedSup_test_iff (f a x : Completion) :
    x ≤ mixedSup f a ↔
      ∀ h, Additive h → comp h a ≤ h → h ≤ comp h f → app h x = BOT := by
  constructor
  · intro hx h hh ha hf
    have he := hh.induction hf (comp_closure_absorb hh.join ha).le
    refine le_antisymm ((app_mono le_rfl hx).trans_eq ?_) (embed_bot_le _)
    rw [mixedSup, ← comp_apply, comp_closure_absorb hh.join ha]
    exact he
  intro test
  apply annihilator_apply_eq_bot.mp
  refine test _ (annihilator_additive _) ?_ ?_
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

/-- For fixed f and a the three Horn rules uniquely determine the result. -/
theorem mixedSup_horn_iff (f a w : Completion) :
    w = mixedSup f a ↔
      (∀ y, app f y ≤ w → y ≤ w) ∧ app a w ≤ w ∧
      (∀ h, Additive h → comp h a ≤ h → h ≤ comp h f → app h w = BOT) := by
  rw [← mixedSup_test_iff]
  exact ⟨by rintro rfl; exact ⟨fun _ => mixedSup_closed, map_closure_le _ _, le_rfl⟩,
    fun h => le_antisymm h.2.2 (mixedSup_le h.1 h.2.1)⟩

/-- Taking the identity in either direction recovers familiar principles. -/
theorem mixedSup_forward (a : Completion) : mixedSup I a = app Y a := by
  refine le_antisymm (mixedSup_le ?_ (unfold_Y a).ge) (Y_le (map_closure_le _ _))
  intro y hy
  rwa [identity_apply] at hy

theorem mixedSup_backward (f : Completion) : mixedSup f I = inductiveSup Set.univ f := by
  have h : app V I = I := by
    apply ext_app
    intro x
    rw [identity_apply]
    exact closure_fixed (identity_apply _).le
  rw [mixedSup, h, identity_apply, covariantSup_identity]

end Hstar.Observation.Completion
