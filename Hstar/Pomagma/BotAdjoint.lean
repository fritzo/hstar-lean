module

public import Hstar.Pomagma.SamplingOrder
public import Hstar.ConjunctionBounds
import Hstar.StrictPairCompleteness
import Hstar.Oracle.CompletedLimits

/-! # A right adjoint to application to a stack of bottoms -/

@[expose] public noncomputable section

namespace Hstar.Term

/-- Return the payload on bottom and TOP on each other argument. -/
def botLift : Term := .app (.app .b (.app .j .div)) .k

end Hstar.Term

namespace Hstar.Pomagma.Completed

open Observation (Behavior Completion)
open Observation.Behavior

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "L" => (Algebra.denote Term.botLift : Behavior)

theorem botLift_apply (x : Behavior) : app L x = div ⊔ app K x :=
  (Algebra.b_apply (app (Algebra.denote .j) div) K x).trans (j_apply div (app K x))

theorem botLift_bot (x : Behavior) : app (app L x) ⊥ = x := by
  rw [botLift_apply, sup_app, div_bot, k_apply, bot_sup_eq]

theorem botLift_gc (z x : Behavior) : app z ⊥ ≤ x ↔ z ≤ app L x := by
  constructor
  · intro h
    apply Behavior.le_of_app_le
    intro a
    by_cases ha : a = ⊥
    · rwa [ha, botLift_bot]
    rw [botLift_apply, sup_app, div_eq_top_of_ne_bot ha, top_sup_eq]
    exact _root_.le_top
  · exact fun h => (app_mono h le_rfl).trans_eq (botLift_bot _)

def botRight : Nat → Behavior
  | 0 => I
  | n + 1 => Algebra.comp L (botRight n)

theorem botApp_gc (n : Nat) (z x : Behavior) :
    app (botApp n) z ≤ x ↔ z ≤ app (botRight n) x := by
  induction n generalizing z with
  | zero => rw [botApp, botRight, Behavior.identity_apply, Behavior.identity_apply]
  | succ n ih =>
    rw [botApp_apply, List.replicate_succ, applyList, ← botApp_apply, ih, botRight,
      Behavior.comp_apply, botLift_gc]

theorem botApp_right (n : Nat) (x : Behavior) : app (botApp n) (app (botRight n) x) = x := by
  induction n with
  | zero => rw [botApp, botRight, Behavior.identity_apply, Behavior.identity_apply]
  | succ n ih =>
    rw [botApp_apply, List.replicate_succ, applyList, botRight, Behavior.comp_apply,
      botLift_bot, ← botApp_apply, ih]

theorem botRight_apply (n : Nat) (x : Behavior) :
    app (botRight n) x = kPow n x ⊔ killableUpper n := by
  have h0 : app (botRight n) ⊥ = killableUpper n := by
    apply le_antisymm
    · rw [← killed_iff_le_killableUpper, ← botApp_apply, botApp_right]
    · rw [← botApp_gc, botApp_apply, killableUpper_killed]
  rw [← h0]
  clear h0
  induction n with
  | zero => rw [botRight, Behavior.identity_apply, Behavior.identity_apply, kPow, sup_bot_eq]
  | succ n ih =>
    rw [botRight, Behavior.comp_apply, Behavior.comp_apply, botLift_apply, botLift_apply, ih, kPow]
    apply Behavior.ext
    intro y
    simp only [sup_app, k_apply, sup_left_comm]

theorem le_botApp_iff (n : Nat) (f : Behavior) :
    f ≤ botApp n ↔ Algebra.comp f (botRight n) ≤ I := by
  constructor
  · intro h
    apply Behavior.le_of_app_le
    intro x
    rw [Behavior.comp_apply, Behavior.identity_apply]
    exact (app_mono h le_rfl).trans_eq (botApp_right n x)
  intro h
  apply Behavior.le_of_app_le
  intro x
  have hu := app_mono h (le_refl (app (botApp n) x))
  rw [Behavior.comp_apply, Behavior.identity_apply] at hu
  exact (app_mono le_rfl ((botApp_gc n x _).mp le_rfl)).trans hu


/-- The same two concrete programs are adjoint on arbitrary unions of profiles. -/
theorem completed_botApp_gc (n : Nat) (z x : Completion) :
    Completion.app (Completion.embed (botApp n)) z ≤ x ↔
      z ≤ Completion.app (Completion.embed (botRight n)) x := by
  have hu : z ≤ Completion.app (Completion.embed (botRight n))
      (Completion.app (Completion.embed (botApp n)) z) := by
    approximate_completion
    exact (botApp_gc _ _ _).mp le_rfl
  constructor
  · exact fun h => hu.trans (Completion.app_mono le_rfl h)
  · intro h
    refine (Completion.app_mono le_rfl h).trans_eq ?_
    approximate_completion
    exact botApp_right _ _

end Hstar.Pomagma.Completed
