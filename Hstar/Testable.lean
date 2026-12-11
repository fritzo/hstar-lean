module

public import Hstar.TestingLogic
public import Hstar.FlatCode
import Hstar.Pair.JoinObstruction
public import Hstar.Unit

/-!
# Exact total inhabitants of testable types

Totality is defined on inhabitants of a closure. The test itself also has
a meaning on arbitrary behaviors, where the closure's fixed-point
hypothesis is needed to recover a value of the source type.
-/

@[expose] public noncomputable section

namespace Hstar.TestingLogic

open Observation (Behavior)
open Observation.Behavior TypeConstruction ClosedLambda

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

/-- A closure together with a test selecting exactly the encoded values
among its inhabitants. The test fails at `BOT` and errors at `TOP`. -/
structure Testable (α : Type) where
  cast : Behavior
  test : Behavior
  encode : α → Behavior
  isClosure : IsClosure cast
  isTest : IsTest test
  test_bot : app test ⊥ = ⊥
  test_top : app test TOP = TOP
  total_iff : ∀ x, app cast x = x ∧ Passes test x ↔ ∃ a, x = encode a

namespace Testable

/-- The exact total inhabitants of a testable closure. -/
def Total {α : Type} (a : Testable α) (x : Behavior) : Prop :=
  app a.cast x = x ∧ Passes a.test x

/-- The test with its input cast inserted. It agrees with the raw test on
inhabitants, and is itself an inhabitant of the arrow to `SEMI`. -/
def testOn {α : Type} (a : Testable α) : Behavior := Algebra.comp a.test a.cast

theorem testOn_apply {α : Type} (a : Testable α) (x : Behavior) :
    app a.testOn x = app a.test (app a.cast x) := Observation.Behavior.comp_apply _ _ _

theorem isTest_testOn {α : Type} (a : Testable α) : IsTest a.testOn :=
  (isTest_iff _).mpr fun x => (a.testOn_apply x).symm ▸ a.isTest.isSemi _

theorem arrow_fixes_testOn {α : Type} (a : Testable α) :
    app (arrow a.cast rawSemi) a.testOn = a.testOn := by
  apply ext
  intro x
  rw [arrow_apply, testOn_apply, a.isClosure.idempotent, testOn_apply]
  exact (rawSemi_fixed_iff _).mpr (a.isTest.isSemi _)

theorem total_encode {α : Type} (a : Testable α) (x : α) : a.Total (a.encode x) :=
  (a.total_iff _).mpr ⟨x, rfl⟩

theorem not_total_bot {α : Type} (a : Testable α) : ¬ a.Total ⊥ := by
  intro h
  exact identity_ne_bot (h.2.symm.trans a.test_bot)

theorem not_total_top {α : Type} (a : Testable α) : ¬ a.Total TOP := by
  intro h
  exact Verdict.identity_ne_top (h.2.symm.trans a.test_top)

/-- Unit uses the identity as its only total value. -/
def unit : Testable Unit where
  cast := unitCast
  test := rawSemi
  encode := fun _ => I
  isClosure := closure_unitCast
  isTest := isTest_rawSemi
  test_bot := (rawSemi_fixed_iff _).mpr (Or.inl rfl)
  test_top := (rawSemi_fixed_iff _).mpr (Or.inr (Or.inr rfl))
  total_iff x := by
    constructor
    · rintro ⟨hf, hp⟩
      rcases (unitCast_fixed_iff _).mp hf with rfl | rfl
      · exact ⟨(), rfl⟩
      · exact (Verdict.identity_ne_top (hp.symm.trans
          ((rawSemi_fixed_iff _).mpr (Or.inr (Or.inr rfl))))).elim
    · rintro ⟨_, rfl⟩
      exact ⟨unitCast_identity, (rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl))⟩

/-- The test `x ↦ SEMI (x I I)` on Boolean selectors. -/
def boolTest : Behavior := lam1 (cst rawSemi ⋆ (v0 ⋆ cst I ⋆ cst I))

theorem boolTest_apply (x : Behavior) : app boolTest x = app rawSemi (app (app x I) I) := by
  unfold boolTest
  beta

theorem boolTest_bot : app boolTest ⊥ = ⊥ := by
  rw [boolTest_apply, bot_apply, bot_apply]
  exact (rawSemi_fixed_iff _).mpr (Or.inl rfl)

theorem boolTest_top : app boolTest TOP = TOP := by
  rw [boolTest_apply, top_apply, top_apply]
  exact (rawSemi_fixed_iff _).mpr (Or.inr (Or.inr rfl))

theorem boolTest_true : Passes boolTest (Algebra.denote .k) := by
  unfold Passes
  rw [boolTest_apply, k_apply]
  exact (rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl))

theorem boolTest_false : Passes boolTest falseSelector := by
  unfold Passes
  rw [boolTest_apply, falseSelector_apply]
  exact (rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl))

/-- Booleans use the two selectors of the disambiguated Boolean cast. -/
def bool : Testable Bool where
  cast := boolCast
  test := boolTest
  encode := fun b => if b then Algebra.denote .k else falseSelector
  isClosure := closure_boolCast
  isTest := (isTest_iff _).mpr fun x => by rw [boolTest_apply]; exact isSemi_rawSemi _
  test_bot := boolTest_bot
  test_top := boolTest_top
  total_iff x := by
    constructor
    · rintro ⟨hf, hp⟩
      rcases (boolCast_fixed_iff _).mp hf with rfl | rfl | rfl | rfl
      · exact (identity_ne_bot (hp.symm.trans boolTest_bot)).elim
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
      · exact (Verdict.identity_ne_top (hp.symm.trans boolTest_top)).elim
    · rintro ⟨b, rfl⟩
      cases b
      · exact ⟨boolCast_false, boolTest_false⟩
      · exact ⟨boolCast_k, boolTest_true⟩

end Testable

theorem testAnd_pass_iff {s t x : Behavior} (hs : IsTest s) (ht : IsTest t) :
    Passes (testAnd s t) x ↔ Passes s x ∧ Passes t x := by
  obtain ⟨a, ha⟩ := hs.verdict x
  obtain ⟨b, hb⟩ := ht.verdict x
  have hPass (v : Verdict) : v.val = I ↔ v = .pass :=
    ⟨fun h => Verdict.val_injective (a₂ := .pass) h, fun h => congrArg Verdict.val h⟩
  simp only [Passes, testAnd_apply_val ha hb, ha, hb, hPass]
  cases a <;> cases b <;> decide

/-! ## Existential quantification over codes -/

open PlotkinFlat

open Classical in
/-- Code enumeration reports an error if any branch errors, pass if some
branch passes and all are free of errors, and otherwise failure. -/
theorem each_verdict {f : Behavior} (hf : IsTest f) :
    app each f = (if ∃ c : Term, app f (quote c) = TOP then TOP
      else if ∃ c : Term, Passes f (quote c) then I else ⊥) := by
  by_cases he : ∃ c : Term, app f (quote c) = TOP
  · rw [ite_eq_left he]
    obtain ⟨c, hc⟩ := he
    exact _root_.le_top.antisymm (hc ▸ le_each f c)
  · rw [ite_eq_right he]
    by_cases hp : ∃ c : Term, Passes f (quote c)
    · rw [ite_eq_left hp]
      obtain ⟨c, hc⟩ := hp
      apply le_antisymm _ ((show app f (quote c) = I from hc) ▸ le_each f c)
      apply each_le.mpr
      intro d
      rcases hf.isSemi (quote d) with h0 | h1 | h2
      · rw [h0]; exact _root_.bot_le
      · rw [h1]
      · exact (he ⟨d, h2⟩).elim
    · rw [ite_eq_right hp]
      apply le_bot_iff.mp
      apply each_le.mpr
      intro d
      rcases hf.isSemi (quote d) with h0 | h1 | h2
      · rw [h0]
      · exact (hp ⟨d, h1⟩).elim
      · exact (he ⟨d, h2⟩).elim

theorem each_pass_iff {s t : Behavior} (hs : IsTest s) (ht : IsTest t) :
    app each (testAnd s t) = I ↔
      (∃ c : Term, Passes s (quote c) ∧ Passes t (quote c)) ∧
      (∀ c : Term, app (testAnd s t) (quote c) ≠ TOP) := by
  rw [each_verdict (hs.and ht)]
  classical
  simp only [testAnd_pass_iff hs ht]
  split_ifs with he hp
  · exact ⟨fun h => (Verdict.identity_ne_top h.symm).elim, fun h => by
      obtain ⟨c, hc⟩ := he
      exact (h.2 c hc).elim⟩
  · exact ⟨fun _ => ⟨hp, fun c hc => he ⟨c, hc⟩⟩, fun _ => rfl⟩
  · exact ⟨fun h => (identity_ne_bot h.symm).elim, fun h => (hp h.1).elim⟩

end Hstar.TestingLogic
