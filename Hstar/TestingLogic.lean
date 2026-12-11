module

public import Hstar.BasicTypes
public import Hstar.TypeClosure
import Hstar.Pair.JoinObstruction
import Hstar.Semi

/-!
# Testing logic: propositions as SEMI-valued tests

A test is a fixed point of `TEST = I -> SEMI`. Its values are `BOT` (fail),
`I` (pass) and `TOP` (error). This module proves TL1-TL6 of
`doc/testing-logic.md`: `TEST` is a closure whose fixed points are the
pointwise SEMI-valued functions, SEMI values act by composition, the
connectives `or` and `and` are tests with the expected truth tables, they
satisfy the lattice-like laws (all of which hold), there is no negation, and
guards behave as expected.

The truth tables are stated through `Verdict`, a three-valued type with
`Verdict.val` into behaviors. `or` is the maximum for `fail < pass < error`,
and `and` is the maximum for `pass < fail < error`.
-/

@[expose] public section

namespace Hstar.Term

/-- `or = \p q x. p x | q x`. -/
def testOr : Term := Expr.closeFin
  ((.app (.app (.const .j) (.app (.var 2) (.var 0))) (.app (.var 1) (.var 0)) :
    Expr (Fin 3)).bindFin.bindFin.bindFin)

/-- `and = \p q x. p x (q x) | q x (p x)`. -/
def testAnd : Term := Expr.closeFin
  ((.app (.app (.const .j) (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))
    (.app (.app (.var 1) (.var 0)) (.app (.var 2) (.var 0))) :
    Expr (Fin 3)).bindFin.bindFin.bindFin)

/-- `guard = \t M x. t x M`. -/
def testGuard : Term := Expr.closeFin
  ((.app (.app (.var 2) (.var 0)) (.var 1) : Expr (Fin 3)).bindFin.bindFin.bindFin)

end Hstar.Term

namespace Hstar.TestingLogic

open Observation (Behavior)
open Observation.Behavior
open TypeConstruction (IsClosure arrow arrow_apply)

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

/-! ## Semibooleans and verdicts -/

/-- `v : SEMI`, i.e. `v` is one of `BOT`, `I`, `TOP`. -/
def IsSemi (v : Behavior) : Prop := v = ⊥ ∨ v = I ∨ v = TOP

/-- The three truth values of the testing logic. -/
inductive Verdict where
  | fail
  | pass
  | error
  deriving DecidableEq

namespace Verdict

/-- `fail = BOT`, `pass = I`, `error = TOP`. -/
def val : Verdict → Behavior
  | fail => ⊥
  | pass => I
  | error => TOP

/-- The maximum for `fail < pass < error`. -/
def or : Verdict → Verdict → Verdict
  | error, _ => error
  | _, error => error
  | pass, _ => pass
  | _, pass => pass
  | fail, fail => fail

/-- The maximum for `pass < fail < error`. -/
def and : Verdict → Verdict → Verdict
  | error, _ => error
  | _, error => error
  | fail, _ => fail
  | _, fail => fail
  | pass, pass => pass

theorem identity_ne_top : I ≠ TOP := by
  intro h
  have hb := congrArg (fun f => app f ⊥) h
  simp only [Observation.Behavior.identity_apply, top_apply] at hb
  exact Observation.Behavior.bot_ne_top hb

theorem val_injective : Function.Injective val := by
  have h1 := Ne.symm identity_ne_bot
  have h2 := identity_ne_top
  have h3 := Observation.Behavior.bot_ne_top
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp only [val] at h; simp_all)

theorem isSemi_val (a : Verdict) : IsSemi a.val := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem exists_val_of_isSemi {v : Behavior} (h : IsSemi v) : ∃ a : Verdict, v = a.val := by
  rcases h with rfl | rfl | rfl
  · exact ⟨fail, rfl⟩
  · exact ⟨pass, rfl⟩
  · exact ⟨error, rfl⟩

theorem isSemi_iff (v : Behavior) : IsSemi v ↔ ∃ a : Verdict, v = a.val :=
  ⟨exists_val_of_isSemi, fun ⟨a, h⟩ => h ▸ isSemi_val a⟩

/-- TL2, pointwise: `BOT y = BOT`, `I y = y`, `TOP y = TOP`. -/
theorem val_apply (a : Verdict) (y : Behavior) :
    app a.val y = match a with | fail => ⊥ | pass => y | error => TOP := by
  cases a
  · exact bot_apply y
  · exact Observation.Behavior.identity_apply y
  · exact top_apply y

theorem val_sup (a b : Verdict) : a.val ⊔ b.val = (Verdict.or a b).val := by
  cases a <;> cases b <;> simp [val, Verdict.or]

theorem val_app_sup (a b : Verdict) :
    app a.val b.val ⊔ app b.val a.val = (Verdict.and a b).val := by
  cases a <;> cases b <;>
    simp [val, Verdict.and, bot_apply, Observation.Behavior.identity_apply, top_apply]

end Verdict

/-! ## TL2: application on semibooleans -/

/-- TL2: `BOT y = BOT`. -/
theorem bot_app (y : Behavior) : app ⊥ y = ⊥ := bot_apply y

/-- TL2: `I y = y`. -/
theorem identity_app (y : Behavior) : app I y = y := Observation.Behavior.identity_apply y

/-- TL2: `TOP y = TOP`. -/
theorem top_app (y : Behavior) : app TOP y = TOP := top_apply y

/-- TL2: semiboolean application is composition. -/
theorem semi_app_eq_comp {v : Behavior} (hv : IsSemi v) (w : Behavior) :
    app v w = Algebra.comp v w := by
  apply ext
  intro x
  rw [Observation.Behavior.comp_apply]
  rcases hv with rfl | rfl | rfl
  · rw [bot_apply, bot_apply, bot_apply]
  · rw [Observation.Behavior.identity_apply, Observation.Behavior.identity_apply]
  · rw [top_apply, top_apply, top_apply]

/-- TL2: semibooleans are closed under application. -/
theorem isSemi_app {v w : Behavior} (hv : IsSemi v) (hw : IsSemi w) : IsSemi (app v w) := by
  rcases hv with rfl | rfl | rfl
  · rw [bot_apply]; exact Or.inl rfl
  · rwa [Observation.Behavior.identity_apply]
  · rw [top_apply]; exact Or.inr (Or.inr rfl)

/-! ## TL1: the closure of tests -/

/-- `TEST = I -> SEMI`. -/
def testType : Behavior := arrow I rawSemi

/-- `p` is a test when `TEST p = p`. -/
def IsTest (p : Behavior) : Prop := app testType p = p

theorem isClosure_rawSemi : IsClosure rawSemi := by
  change closure rawSemi = rawSemi
  rw [rawSemi_eq_semiCandidate]
  exact closure_semiCandidate

theorem rawSemi_fixed_iff (v : Behavior) : app rawSemi v = v ↔ IsSemi v := by
  rw [rawSemi_eq_semiCandidate]
  exact semiCandidate_fixed_iff v

theorem isSemi_rawSemi (v : Behavior) : IsSemi (app rawSemi v) := by
  rw [rawSemi_eq_semiCandidate]
  exact semiCandidate_range v

/-- TL1: `TEST` is a closure. -/
theorem isClosure_testType : IsClosure testType :=
  TypeConstruction.isClosure_identity.arrow isClosure_rawSemi

/-- TL1: `TEST f = \x. SEMI (f x)`. -/
theorem testType_apply (f x : Behavior) : app (app testType f) x = app rawSemi (app f x) := by
  rw [testType, arrow_apply, Observation.Behavior.identity_apply]

/-- TL1: `p` is a test iff every value `p x` is `BOT`, `I` or `TOP`. -/
theorem isTest_iff (p : Behavior) : IsTest p ↔ ∀ x, IsSemi (app p x) := by
  constructor
  · intro h x
    rw [← h, testType_apply]
    exact isSemi_rawSemi _
  · intro h
    apply ext
    intro x
    rw [testType_apply]
    exact (rawSemi_fixed_iff _).mpr (h x)

/-- TL1, verdict form. -/
theorem isTest_iff_verdict (p : Behavior) :
    IsTest p ↔ ∀ x, ∃ a : Verdict, app p x = a.val := by
  simp only [isTest_iff, Verdict.isSemi_iff]

theorem IsTest.isSemi {p : Behavior} (h : IsTest p) (x : Behavior) : IsSemi (app p x) :=
  (isTest_iff p).mp h x

theorem IsTest.verdict {p : Behavior} (h : IsTest p) (x : Behavior) :
    ∃ a : Verdict, app p x = a.val :=
  (isTest_iff_verdict p).mp h x

/-- Every `TEST f` is a test. -/
theorem isTest_testType_apply (f : Behavior) : IsTest (app testType f) :=
  isClosure_testType.idempotent f

/-- SEMI itself is a test. -/
theorem isTest_rawSemi : IsTest rawSemi :=
  (isTest_iff _).mpr isSemi_rawSemi

/-! ## TL3: connectives -/

/-- `or p q = \x. p x | q x`. -/
def testOr (p q : Behavior) : Behavior := app (app (Algebra.denote .testOr) p) q

/-- `and p q = \x. p x (q x) | q x (p x)`. -/
def testAnd (p q : Behavior) : Behavior := app (app (Algebra.denote .testAnd) p) q

theorem testOr_apply (p q x : Behavior) : app (testOr p q) x = app p x ⊔ app q x := by
  simp only [testOr, Term.testOr, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  exact j_apply _ _

theorem testAnd_apply (p q x : Behavior) :
    app (testAnd p q) x = app (app p x) (app q x) ⊔ app (app q x) (app p x) := by
  simp only [testAnd, Term.testAnd, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  exact j_apply _ _

theorem testOr_eq_sup (p q : Behavior) : testOr p q = p ⊔ q := by
  apply ext
  intro x
  rw [testOr_apply, sup_app]

/-- TL3: pointwise `or` is the maximum for `fail < pass < error`. -/
theorem testOr_apply_val {p q x : Behavior} {a b : Verdict}
    (hp : app p x = a.val) (hq : app q x = b.val) :
    app (testOr p q) x = (Verdict.or a b).val := by
  rw [testOr_apply, hp, hq, Verdict.val_sup]

/-- TL3: pointwise `and` is `error` if either is, else `pass` if both are,
else `fail`. -/
theorem testAnd_apply_val {p q x : Behavior} {a b : Verdict}
    (hp : app p x = a.val) (hq : app q x = b.val) :
    app (testAnd p q) x = (Verdict.and a b).val := by
  rw [testAnd_apply, hp, hq, Verdict.val_app_sup]

/-- TL3: `or` of tests is a test. -/
theorem IsTest.or {p q : Behavior} (hp : IsTest p) (hq : IsTest q) : IsTest (testOr p q) := by
  rw [isTest_iff_verdict]
  intro x
  obtain ⟨a, ha⟩ := hp.verdict x
  obtain ⟨b, hb⟩ := hq.verdict x
  exact ⟨_, testOr_apply_val ha hb⟩

/-- TL3: `and` of tests is a test. -/
theorem IsTest.and {p q : Behavior} (hp : IsTest p) (hq : IsTest q) : IsTest (testAnd p q) := by
  rw [isTest_iff_verdict]
  intro x
  obtain ⟨a, ha⟩ := hp.verdict x
  obtain ⟨b, hb⟩ := hq.verdict x
  exact ⟨_, testAnd_apply_val ha hb⟩

/-! ## TL4: laws

All the listed laws hold on tests. Commutativity of both connectives,
associativity and idempotence of `or`, the unit `\x. BOT` of `or`, and
absorption by `\x. TOP` hold for all behaviors. -/

/-- `\x. v` -/
def constant (v : Behavior) : Behavior := app (Algebra.denote .k) v

theorem constant_apply (v x : Behavior) : app (constant v) x = v := k_apply v x

theorem isTest_constant {v : Behavior} (hv : IsSemi v) : IsTest (constant v) :=
  (isTest_iff _).mpr fun x => by rw [constant_apply]; exact hv

theorem testOr_comm (p q : Behavior) : testOr p q = testOr q p := by
  rw [testOr_eq_sup, testOr_eq_sup, sup_comm]

theorem testOr_assoc (p q r : Behavior) : testOr (testOr p q) r = testOr p (testOr q r) := by
  simp only [testOr_eq_sup, sup_assoc]

theorem testOr_idem (p : Behavior) : testOr p p = p := by
  rw [testOr_eq_sup, sup_idem]

theorem testAnd_comm (p q : Behavior) : testAnd p q = testAnd q p := by
  apply ext
  intro x
  rw [testAnd_apply, testAnd_apply, sup_comm]

/-- Pointwise reduction of a law to the verdict tables. -/
private theorem ext_verdict {f g : Behavior}
    (h : ∀ x, ∃ a : Verdict, app f x = a.val ∧ app g x = a.val) : f = g := by
  apply ext
  intro x
  obtain ⟨a, hf, hg⟩ := h x
  rw [hf, hg]

theorem testAnd_assoc {p q r : Behavior} (hp : IsTest p) (hq : IsTest q) (hr : IsTest r) :
    testAnd (testAnd p q) r = testAnd p (testAnd q r) := by
  apply ext_verdict
  intro x
  obtain ⟨a, ha⟩ := hp.verdict x
  obtain ⟨b, hb⟩ := hq.verdict x
  obtain ⟨c, hc⟩ := hr.verdict x
  refine ⟨_, testAnd_apply_val (testAnd_apply_val ha hb) hc,
    (testAnd_apply_val ha (testAnd_apply_val hb hc)).trans ?_⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem testAnd_idem {p : Behavior} (hp : IsTest p) : testAnd p p = p := by
  apply ext
  intro x
  obtain ⟨a, ha⟩ := hp.verdict x
  rw [testAnd_apply_val ha ha, ha]
  cases a <;> rfl

theorem testOr_bot (p : Behavior) : testOr (constant ⊥) p = p := by
  apply ext
  intro x
  rw [testOr_apply, constant_apply, bot_sup_eq]

theorem testAnd_identity {p : Behavior} (hp : IsTest p) : testAnd (constant I) p = p := by
  apply ext
  intro x
  obtain ⟨a, ha⟩ := hp.verdict x
  have h1 : app (constant I) x = Verdict.pass.val := constant_apply _ _
  rw [testAnd_apply_val h1 ha, ha]
  cases a <;> rfl

theorem testOr_top (p : Behavior) : testOr (constant TOP) p = constant TOP := by
  apply ext
  intro x
  rw [testOr_apply, constant_apply, top_sup_eq]

theorem testAnd_top (p : Behavior) : testAnd (constant TOP) p = constant TOP := by
  apply ext
  intro x
  rw [testAnd_apply, constant_apply, top_apply, top_sup_eq]

theorem testAnd_testOr {p q r : Behavior} (hp : IsTest p) (hq : IsTest q) (hr : IsTest r) :
    testAnd p (testOr q r) = testOr (testAnd p q) (testAnd p r) := by
  apply ext_verdict
  intro x
  obtain ⟨a, ha⟩ := hp.verdict x
  obtain ⟨b, hb⟩ := hq.verdict x
  obtain ⟨c, hc⟩ := hr.verdict x
  refine ⟨_, testAnd_apply_val ha (testOr_apply_val hb hc),
    (testOr_apply_val (testAnd_apply_val ha hb) (testAnd_apply_val ha hc)).trans ?_⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem testOr_testAnd {p q r : Behavior} (hp : IsTest p) (hq : IsTest q) (hr : IsTest r) :
    testOr p (testAnd q r) = testAnd (testOr p q) (testOr p r) := by
  apply ext_verdict
  intro x
  obtain ⟨a, ha⟩ := hp.verdict x
  obtain ⟨b, hb⟩ := hq.verdict x
  obtain ⟨c, hc⟩ := hr.verdict x
  refine ⟨_, testOr_apply_val ha (testAnd_apply_val hb hc),
    (testAnd_apply_val (testOr_apply_val ha hb) (testOr_apply_val ha hc)).trans ?_⟩
  cases a <;> cases b <;> cases c <;> rfl

/-! ## TL5: no negation -/

/-- TL5: no behavior sends `BOT` to `I` and `I` to `BOT`. -/
theorem no_negation (n : Behavior) : ¬ (app n ⊥ = I ∧ app n I = ⊥) := by
  rintro ⟨h0, h1⟩
  have hm := app_mono (le_rfl : n ≤ n) (_root_.bot_le : (⊥ : Behavior) ≤ I)
  rw [h0, h1] at hm
  exact identity_ne_bot (le_bot_iff.mp hm)

/-- TL5 on tests: no behavior sends every failing test to a passing one and
every passing test to a failing one, even pointwise. -/
theorem no_test_negation (n : Behavior) :
    ¬ ∀ p, IsTest p → ∀ x, (app p x = ⊥ → app (app n p) x = I) ∧
      (app p x = I → app (app n p) x = ⊥) := by
  intro h
  have h0 := (h (constant ⊥) (isTest_constant (Or.inl rfl)) ⊥).1 (constant_apply _ _)
  have h1 := (h (constant I) (isTest_constant (Or.inr (Or.inl rfl))) ⊥).2 (constant_apply _ _)
  have hc : constant ⊥ ≤ constant I := app_mono le_rfl _root_.bot_le
  have hm := app_mono (app_mono (le_rfl : n ≤ n) hc) (le_rfl : (⊥ : Behavior) ≤ ⊥)
  rw [h0, h1] at hm
  exact identity_ne_bot (le_bot_iff.mp hm)

/-! ## TL6: guards -/

/-- `guard t M = \x. t x M`. -/
def guard (t m : Behavior) : Behavior := app (app (Algebra.denote .testGuard) t) m

theorem guard_apply (t m x : Behavior) : app (guard t m) x = app (app t x) m := by
  simp only [guard, Term.testGuard, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

/-- TL6: a guard returns `M` where `x` passes. -/
theorem guard_pass {t x : Behavior} (h : app t x = I) (m : Behavior) : app (guard t m) x = m := by
  rw [guard_apply, h, Observation.Behavior.identity_apply]

/-- TL6: a guard returns `BOT` where `x` fails. -/
theorem guard_fail {t x : Behavior} (h : app t x = ⊥) (m : Behavior) : app (guard t m) x = ⊥ := by
  rw [guard_apply, h, bot_apply]

/-- TL6: a guard returns `TOP` where `x` errors. -/
theorem guard_error {t x : Behavior} (h : app t x = TOP) (m : Behavior) :
    app (guard t m) x = TOP := by
  rw [guard_apply, h, top_apply]

/-- TL6, for tests: the three cases are exhaustive. -/
theorem guard_cases {t : Behavior} (ht : IsTest t) (m x : Behavior) :
    (app t x = ⊥ ∧ app (guard t m) x = ⊥) ∨ (app t x = I ∧ app (guard t m) x = m) ∨
      (app t x = TOP ∧ app (guard t m) x = TOP) := by
  rcases ht.isSemi x with h | h | h
  · exact Or.inl ⟨h, guard_fail h m⟩
  · exact Or.inr (Or.inl ⟨h, guard_pass h m⟩)
  · exact Or.inr (Or.inr ⟨h, guard_error h m⟩)

/-! ## Tested abstraction and subtesting -/

/-- A test passes at `x` when its verdict there is the identity. -/
def Passes (t x : Behavior) : Prop := app t x = I

/-- Tested abstraction with variable body `m`: `\x. t x (m x)`. -/
def tested (t m : Behavior) : Behavior := app (app (Algebra.denote .s) t) m

theorem tested_apply (t m x : Behavior) : app (tested t m) x = app (app t x) (app m x) := by
  exact Algebra.s_apply t m x

theorem tested_pass {t x : Behavior} (h : Passes t x) (m : Behavior) :
    app (tested t m) x = app m x := by
  rw [tested_apply, show app t x = I from h, Observation.Behavior.identity_apply]

/-- Subtesting compares passing inputs. Application by the left verdict
preserves its own failure and error. -/
def Subtest (s t : Behavior) : Prop := s = tested s t

theorem subtest_iff {s t : Behavior} (hs : IsTest s) :
    Subtest s t ↔ ∀ x, Passes s x → Passes t x := by
  constructor
  · intro h x hx
    have he := congrArg (fun f => app f x) h
    rw [tested_apply, show app s x = I from hx, Observation.Behavior.identity_apply] at he
    exact he.symm
  · intro h
    apply ext
    intro x
    rw [tested_apply]
    rcases hs.isSemi x with hx | hx | hx
    · rw [hx, bot_apply]
    · rw [hx, Observation.Behavior.identity_apply, show app t x = I from h x hx]
    · rw [hx, top_apply]

theorem Subtest.refl {t : Behavior} (ht : IsTest t) : Subtest t t :=
  (subtest_iff ht).mpr fun _ h => h

theorem Subtest.elim {s t x : Behavior} (hs : IsTest s) (h : Subtest s t) (hx : Passes s x) :
    Passes t x := (subtest_iff hs).mp h x hx

theorem Subtest.trans {r s t : Behavior} (hr : IsTest r) (hs : IsTest s)
    (hrs : Subtest r s) (hst : Subtest s t) : Subtest r t :=
  (subtest_iff hr).mpr fun x hx => (subtest_iff hs).mp hst x ((subtest_iff hr).mp hrs x hx)

theorem subtest_bot_top : Subtest (⊥ : Behavior) TOP ∧ Subtest TOP ⊥ ∧ (⊥ : Behavior) ≠ TOP := by
  refine ⟨?_, ?_, Observation.Behavior.bot_ne_top⟩
  · apply ext
    intro x
    rw [tested_apply, bot_apply, bot_apply]
  · apply ext
    intro x
    rw [tested_apply, top_apply, top_apply]

/-- Guarded comparison of two bodies, with a common test. -/
def GuardedLE (t m n : Behavior) : Prop := tested t m ≤ tested t n

/-- Guarded equality of two bodies, with a common test. -/
def GuardedEq (t m n : Behavior) : Prop := tested t m = tested t n

theorem guardedLE_iff {t m n : Behavior} (ht : IsTest t) :
    GuardedLE t m n ↔ ∀ x, Passes t x → app m x ≤ app n x := by
  constructor
  · intro h x hx
    have he := app_mono h (le_refl x)
    rw [tested_apply, tested_apply, show app t x = I from hx,
      Observation.Behavior.identity_apply, Observation.Behavior.identity_apply] at he
    exact he
  · intro h
    apply Algebra.le_of_app_le
    intro x
    change app (tested t m) x ≤ app (tested t n) x
    rw [tested_apply, tested_apply]
    rcases ht.isSemi x with hx | hx | hx
    · simp only [hx, bot_apply, le_refl]
    · simpa only [hx, Observation.Behavior.identity_apply] using h x hx
    · simp only [hx, top_apply, le_refl]

theorem guardedEq_iff {t m n : Behavior} (ht : IsTest t) :
    GuardedEq t m n ↔ ∀ x, Passes t x → app m x = app n x := by
  constructor
  · intro h x hx
    exact ((guardedLE_iff ht).mp h.le x hx).antisymm
      ((guardedLE_iff ht).mp h.ge x hx)
  · intro h
    exact ((guardedLE_iff ht).mpr fun x hx => (h x hx).le).antisymm
      ((guardedLE_iff ht).mpr fun x hx => (h x hx).ge)

theorem GuardedEq.elim {t m n x : Behavior} (h : GuardedEq t m n) (hx : Passes t x) :
    app m x = app n x := by
  have he := congrArg (fun f => app f x) h
  rw [tested_pass hx, tested_pass hx] at he
  exact he

theorem GuardedLE.weaken {s t m n : Behavior} (hs : IsTest s) (ht : IsTest t)
    (hst : Subtest s t) (h : GuardedLE t m n) : GuardedLE s m n :=
  (guardedLE_iff hs).mpr fun x hx => (guardedLE_iff ht).mp h x ((subtest_iff hs).mp hst x hx)

theorem GuardedEq.weaken {s t m n : Behavior} (hs : IsTest s) (ht : IsTest t)
    (hst : Subtest s t) (h : GuardedEq t m n) : GuardedEq s m n :=
  (guardedEq_iff hs).mpr fun x hx => (guardedEq_iff ht).mp h x ((subtest_iff hs).mp hst x hx)

theorem GuardedEq.app {t f g m n : Behavior} (ht : IsTest t)
    (hf : GuardedEq t f g) (hm : GuardedEq t m n) :
    GuardedEq t (tested f m) (tested g n) := by
  apply (guardedEq_iff ht).mpr
  intro x hx
  rw [tested_apply, tested_apply, (guardedEq_iff ht).mp hf x hx, (guardedEq_iff ht).mp hm x hx]

end Hstar.TestingLogic
