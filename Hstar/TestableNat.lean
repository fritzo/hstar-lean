module

public import Hstar.TestableAlgebraic
import Hstar.Pair.JoinObstruction

/-!
# Total Scott numerals

The natural-number cast is the least closure of the optional-value step.
The test is the least fixed point of the Scott eliminator with a passing
zero branch and a recursive successor branch. A passing test has a finite
unfolding witness, which rules out diverging, partial, and infinite values.
-/

@[expose] public noncomputable section

namespace Hstar.TestingLogic.Testable

open Observation (Behavior)
open Observation.Behavior TypeConstruction ClosedLambda

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

def numeral : Nat → Behavior
  | 0 => K
  | n + 1 => inr (numeral n)

/-- The optional-value cast as a finite function of its payload cast. -/
def natTypeStep : Behavior := Algebra.comp (app (Algebra.denote .intersection) maybeCast) maybeMapProgram

theorem natTypeStep_apply (a : Behavior) : app natTypeStep a = maybeType a := by
  rw [natTypeStep, Observation.Behavior.comp_apply, intersection_apply]
  rfl

def natType : Behavior := closedFixedPoint natTypeStep

theorem natType_isClosure : IsClosure natType := isClosure_closedFixedPoint _

theorem natType_unfold : natType = maybeType natType := by
  calc
    natType = app natTypeStep natType := closedFixedPoint_unfold_of_preserves _ fun a _ => by
      rw [natTypeStep_apply, maybeType]
      exact closure_intersection _ _
    _ = maybeType natType := natTypeStep_apply _

theorem natType_fixed_iff (x : Behavior) : app natType x = x ↔ x = TOP ∨ x = ⊥ ∨ x = K ∨
    ∃ p, x = inr p ∧ app natType p = p := by
  conv_lhs => rw [natType_unfold]
  exact maybeType_fixed_iff natType_isClosure

def natTestStep : Behavior := lam2 (cst rawSemi ⋆ (v0 ⋆ cst I ⋆ v1))

theorem natTestStep_apply (r x : Behavior) :
    app (app natTestStep r) x = app rawSemi (app (app x I) r) := by
  unfold natTestStep
  beta

def natTest : Behavior := fixed natTestStep

theorem natTest_apply (x : Behavior) : app natTest x = app rawSemi (app (app x I) natTest) := by
  conv_lhs => rw [natTest, fixed_unfold]
  exact natTestStep_apply _ _

theorem natTest_isTest : IsTest natTest :=
  (isTest_iff _).mpr fun x => (natTest_apply x).symm ▸ isSemi_rawSemi _

theorem natTest_bot : app natTest ⊥ = ⊥ := by
  rw [natTest_apply, bot_apply, bot_apply]
  exact (rawSemi_fixed_iff _).mpr (Or.inl rfl)

theorem natTest_top : app natTest TOP = TOP := by
  rw [natTest_apply, top_apply, top_apply]
  exact (rawSemi_fixed_iff _).mpr (Or.inr (Or.inr rfl))

theorem natTest_zero : Passes natTest K := by
  rw [Passes, natTest_apply, k_apply]
  exact (rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl))

theorem natTest_succ (p : Behavior) : app natTest (inr p) = app natTest p := by
  conv_lhs => rw [natTest_apply, inr_apply]
  exact (rawSemi_fixed_iff _).mpr (natTest_isTest.isSemi p)

theorem natType_numeral (n : Nat) : app natType (numeral n) = numeral n := by
  induction n with
  | zero => exact (natType_fixed_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  | succ n ih => exact (natType_fixed_iff _).mpr (Or.inr (Or.inr (Or.inr ⟨_, rfl, ih⟩)))

theorem natTest_numeral (n : Nat) : Passes natTest (numeral n) := by
  induction n with
  | zero => exact natTest_zero
  | succ n ih =>
      unfold Passes at *
      rw [numeral, natTest_succ]
      exact ih

private theorem exists_unfold_natTest_of_pass {x : Behavior} (h : Passes natTest x) :
    ∃ n, app (unfold natTestStep n) x ≠ ⊥ := by
  by_contra! he
  have hb : app natTest x ≤ ⊥ :=
    (fixed_app_le_iff_unfold natTestStep x ⊥).mpr fun n => (he n).le
  exact identity_ne_bot (h.symm.trans (le_bot_iff.mp hb))

private theorem numeral_of_unfold (n : Nat) (x : Behavior) (hc : app natType x = x)
    (hp : Passes natTest x) (h : app (unfold natTestStep n) x ≠ ⊥) : ∃ k, x = numeral k := by
  induction n generalizing x with
  | zero => exact (h (bot_apply _)).elim
  | succ n ih =>
      rcases (natType_fixed_iff x).mp hc with rfl | rfl | rfl | ⟨p, rfl, hp'⟩
      · exact (Verdict.identity_ne_top (hp.symm.trans natTest_top)).elim
      · exact (identity_ne_bot (hp.symm.trans natTest_bot)).elim
      · exact ⟨0, rfl⟩
      · change app (app natTestStep (unfold natTestStep n)) (inr p) ≠ ⊥ at h
        rw [natTestStep_apply, inr_apply] at h
        have hpPass : Passes natTest p := (natTest_succ p).symm.trans hp
        have hpFinite : app (unfold natTestStep n) p ≠ ⊥ := fun he =>
          h ((congrArg (app rawSemi) he).trans ((rawSemi_fixed_iff _).mpr (Or.inl rfl)))
        obtain ⟨k, rfl⟩ := ih p hp' hpPass hpFinite
        exact ⟨k + 1, rfl⟩

theorem nat_total_iff (x : Behavior) : app natType x = x ∧ Passes natTest x ↔
    ∃ n, x = numeral n := by
  constructor
  · rintro ⟨hf, hp⟩
    obtain ⟨n, hn⟩ := exists_unfold_natTest_of_pass hp
    exact numeral_of_unfold n x hf hp hn
  · rintro ⟨n, rfl⟩
    exact ⟨natType_numeral n, natTest_numeral n⟩

def nat : Testable Nat where
  cast := natType
  test := natTest
  encode := numeral
  isClosure := natType_isClosure
  isTest := natTest_isTest
  test_bot := natTest_bot
  test_top := natTest_top
  total_iff := nat_total_iff

end Hstar.TestingLogic.Testable
