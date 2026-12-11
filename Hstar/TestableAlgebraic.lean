module

public import Hstar.Testable
public import Hstar.Maybe
public import Hstar.Prod
public import Hstar.Sum
import Hstar.Pair.JoinObstruction

/-! # Totality tests for products, sums, and optional values -/

@[expose] public noncomputable section

namespace Hstar.TestingLogic.Testable

open Observation (Behavior)
open Observation.Behavior TypeConstruction ClosedLambda

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

theorem refine_fixed_iff {a d x : Behavior} (ha : IsClosure a) :
    app (intersection a d) x = x ↔ app a x = x ∧ app d x ≤ x := by
  rw [intersection_fixed_iff]
  exact and_congr_left' ⟨fun h => h.antisymm (ha.extensive x), Eq.le⟩

def prodMap (a b : Behavior) : Behavior :=
  lam1 (cst (Algebra.denote .pair) ⋆ (cst a ⋆ (v0 ⋆ cst K)) ⋆
    (cst b ⋆ (v0 ⋆ cst falseSelector)))

theorem prodMap_apply (a b x : Behavior) :
    app (prodMap a b) x = Algebra.pair (app a (app x K)) (app b (app x falseSelector)) := by
  unfold prodMap
  beta

def prodType (a b : Behavior) : Behavior := intersection prodCast (prodMap a b)

theorem prodType_fixed_iff {a b x : Behavior} (ha : IsClosure a) (hb : IsClosure b) :
    app (prodType a b) x = x ↔ x = TOP ∨
      ∃ u v, x = Algebra.pair u v ∧ app a u = u ∧ app b v = v := by
  rw [prodType, refine_fixed_iff closure_prodCast]
  constructor
  · rintro ⟨hf, hm⟩
    rcases (prodCast_fixed_iff _).mp hf with rfl | ⟨u, v, rfl⟩
    · exact Or.inl rfl
    · rw [prodMap_apply, pair_k_apply, pair_false_apply] at hm
      have hu := app_mono hm (le_refl K)
      have hv := app_mono hm (le_refl falseSelector)
      simp only [pair_k_apply] at hu
      simp only [pair_false_apply] at hv
      exact Or.inr ⟨u, v, rfl, hu.antisymm (ha.extensive _), hv.antisymm (hb.extensive _)⟩
  · rintro (rfl | ⟨u, v, rfl, hu, hv⟩)
    · exact ⟨prodCast_top, _root_.le_top⟩
    · refine ⟨prodCast_pair _ _, ?_⟩
      rw [prodMap_apply, pair_k_apply, pair_false_apply, hu, hv]

def fieldTest (t sel : Behavior) : Behavior := lam1 (cst t ⋆ (v0 ⋆ cst sel))

theorem fieldTest_apply (t sel x : Behavior) : app (fieldTest t sel) x = app t (app x sel) := by
  unfold fieldTest
  beta

theorem isTest_fieldTest {t : Behavior} (ht : IsTest t) (sel : Behavior) :
    IsTest (fieldTest t sel) :=
  (isTest_iff _).mpr fun x => (fieldTest_apply t sel x).symm ▸ ht.isSemi _

def prodTest (s t : Behavior) : Behavior := testAnd (fieldTest s K) (fieldTest t falseSelector)

theorem isTest_prodTest {s t : Behavior} (hs : IsTest s) (ht : IsTest t) : IsTest (prodTest s t) :=
  (isTest_fieldTest hs _).and (isTest_fieldTest ht _)

theorem prodTest_pass_iff_fields {s t p : Behavior} (hs : IsTest s) (ht : IsTest t) :
    Passes (prodTest s t) p ↔ Passes s (app p K) ∧ Passes t (app p falseSelector) := by
  rw [prodTest, testAnd_pass_iff (isTest_fieldTest hs _) (isTest_fieldTest ht _)]
  simp only [Passes, fieldTest_apply]

theorem prodTest_pass_of_fields {s t p : Behavior} (hs : IsTest s) (ht : IsTest t)
    (hleft : Passes s (app p K)) (hright : Passes t (app p falseSelector)) : Passes (prodTest s t) p :=
  (prodTest_pass_iff_fields hs ht).mpr ⟨hleft, hright⟩

theorem prodTest_pass_pair_iff {s t : Behavior} (hs : IsTest s) (ht : IsTest t) (u v : Behavior) :
    Passes (prodTest s t) (Algebra.pair u v) ↔ Passes s u ∧ Passes t v := by
  rw [prodTest_pass_iff_fields hs ht, pair_k_apply, pair_false_apply]

theorem prodTest_bot_of {s t : Behavior} (hs : app s ⊥ = ⊥) (ht : app t ⊥ = ⊥) :
    app (prodTest s t) ⊥ = ⊥ := by
  rw [prodTest, testAnd_apply, fieldTest_apply, fieldTest_apply, bot_apply, bot_apply,
    hs, ht, bot_apply, sup_idem]

theorem prodTest_top_of {s t : Behavior} (hs : app s TOP = TOP) (ht : app t TOP = TOP) :
    app (prodTest s t) TOP = TOP := by
  rw [prodTest, testAnd_apply, fieldTest_apply, fieldTest_apply, top_apply, top_apply,
    hs, ht, top_apply, sup_idem]

/-- Both fields of a total product are total, with their own closure and test. -/
def prod {α β : Type} (a : Testable α) (b : Testable β) : Testable (α × β) where
  cast := prodType a.cast b.cast
  test := prodTest a.test b.test
  encode := fun p => Algebra.pair (a.encode p.1) (b.encode p.2)
  isClosure := closure_intersection _ _
  isTest := isTest_prodTest a.isTest b.isTest
  test_bot := prodTest_bot_of a.test_bot b.test_bot
  test_top := prodTest_top_of a.test_top b.test_top
  total_iff x := by
    constructor
    · rintro ⟨hf, hp⟩
      rcases (prodType_fixed_iff a.isClosure b.isClosure).mp hf with rfl | ⟨u, v, rfl, hu, hv⟩
      · exact (Verdict.identity_ne_top (hp.symm.trans (prodTest_top_of a.test_top b.test_top))).elim
      · obtain ⟨hs, ht⟩ := (prodTest_pass_pair_iff a.isTest b.isTest u v).mp hp
        obtain ⟨i, rfl⟩ := (a.total_iff u).mp ⟨hu, hs⟩
        obtain ⟨j, rfl⟩ := (b.total_iff v).mp ⟨hv, ht⟩
        exact ⟨(i, j), rfl⟩
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨(prodType_fixed_iff a.isClosure b.isClosure).mpr
        (Or.inr ⟨_, _, rfl, (a.total_encode i).1, (b.total_encode j).1⟩),
        (prodTest_pass_pair_iff a.isTest b.isTest _ _).mpr ⟨(a.total_encode i).2, (b.total_encode j).2⟩⟩

theorem prod_total {α β : Type} {a : Testable α} {b : Testable β} {u v : Behavior}
    (hu : a.Total u) (hv : b.Total v) : (a.prod b).Total (Algebra.pair u v) := by
  obtain ⟨i, rfl⟩ := (a.total_iff _).mp hu
  obtain ⟨j, rfl⟩ := (b.total_iff _).mp hv
  exact (a.prod b).total_encode (i, j)

theorem prod_total_iff {α β : Type} {a : Testable α} {b : Testable β} {u v : Behavior} :
    (a.prod b).Total (Algebra.pair u v) ↔ a.Total u ∧ b.Total v := by
  constructor
  · intro h
    obtain ⟨⟨i, j⟩, he⟩ := ((a.prod b).total_iff _).mp h
    change Algebra.pair u v = Algebra.pair (a.encode i) (b.encode j) at he
    have hu := congrArg (fun p => app p K) he
    have hv := congrArg (fun p => app p falseSelector) he
    rw [pair_k_apply, pair_k_apply] at hu
    rw [pair_false_apply, pair_false_apply] at hv
    exact ⟨hu ▸ a.total_encode i, hv ▸ b.total_encode j⟩
  · rintro ⟨hu, hv⟩
    exact prod_total hu hv

def sumMap (a b : Behavior) : Behavior := lam1 (v0 ⋆
  cst (Algebra.comp (Algebra.denote .inl) a) ⋆ cst (Algebra.comp (Algebra.denote .inr) b))

theorem sumMap_apply (a b x : Behavior) : app (sumMap a b) x =
    app (app x (Algebra.comp (Algebra.denote .inl) a)) (Algebra.comp (Algebra.denote .inr) b) := by
  unfold sumMap
  beta

def sumType (a b : Behavior) : Behavior := intersection sumCast (sumMap a b)

theorem sumType_fixed_iff {a b x : Behavior} (ha : IsClosure a) (hb : IsClosure b) :
    app (sumType a b) x = x ↔ x = TOP ∨ x = ⊥ ∨
      (∃ u, x = inl u ∧ app a u = u) ∨ (∃ v, x = inr v ∧ app b v = v) := by
  rw [sumType, refine_fixed_iff closure_sumCast]
  constructor
  · rintro ⟨hf, hm⟩
    rcases (sumCast_fixed_iff _).mp hf with rfl | ⟨u, rfl⟩ | ⟨v, rfl⟩ | rfl
    · exact Or.inl rfl
    · rw [sumMap_apply, inl_apply, Observation.Behavior.comp_apply] at hm
      change inl (app a u) ≤ inl u at hm
      have hu := app_mono (app_mono hm (le_refl I)) (le_refl I)
      simp only [inl_apply, Observation.Behavior.identity_apply] at hu
      exact Or.inr (Or.inr (Or.inl ⟨u, rfl, hu.antisymm (ha.extensive _)⟩))
    · rw [sumMap_apply, inr_apply, Observation.Behavior.comp_apply] at hm
      change inr (app b v) ≤ inr v at hm
      have hv := app_mono (app_mono hm (le_refl I)) (le_refl I)
      simp only [inr_apply, Observation.Behavior.identity_apply] at hv
      exact Or.inr (Or.inr (Or.inr ⟨v, rfl, hv.antisymm (hb.extensive _)⟩))
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨u, rfl, hu⟩ | ⟨v, rfl, hv⟩)
    · exact ⟨sumCast_top, _root_.le_top⟩
    · refine ⟨sumCast_bot, ?_⟩
      rw [sumMap_apply, bot_apply, bot_apply]
    · refine ⟨sumCast_inl _, ?_⟩
      rw [sumMap_apply, inl_apply, Observation.Behavior.comp_apply, hu]
      exact le_rfl
    · refine ⟨sumCast_inr _, ?_⟩
      rw [sumMap_apply, inr_apply, Observation.Behavior.comp_apply, hv]
      exact le_rfl

/-- Apply the chosen branch and cast its verdict to a semiboolean. -/
def branchTest (l r : Behavior) : Behavior := lam1 (cst rawSemi ⋆ (v0 ⋆ cst l ⋆ cst r))

theorem branchTest_apply (l r x : Behavior) :
    app (branchTest l r) x = app rawSemi (app (app x l) r) := by
  unfold branchTest
  beta

/-- The two-branch test parameterized by its branch handlers. -/
def branchTestProgram : Behavior := lam3 (cst rawSemi ⋆ (v0 ⋆ v2 ⋆ v1))

theorem branchTestProgram_apply (l r : Behavior) :
    app (app branchTestProgram l) r = branchTest l r := by
  apply ext
  intro x
  rw [branchTest_apply]
  unfold branchTestProgram
  beta

theorem isTest_branchTest (l r : Behavior) : IsTest (branchTest l r) :=
  (isTest_iff _).mpr fun x => (branchTest_apply l r x).symm ▸ isSemi_rawSemi _

theorem branchTest_bot (l r : Behavior) : app (branchTest l r) ⊥ = ⊥ := by
  rw [branchTest_apply, bot_apply, bot_apply]
  exact (rawSemi_fixed_iff _).mpr (Or.inl rfl)

theorem branchTest_top (l r : Behavior) : app (branchTest l r) TOP = TOP := by
  rw [branchTest_apply, top_apply, top_apply]
  exact (rawSemi_fixed_iff _).mpr (Or.inr (Or.inr rfl))

theorem branchTest_inl {l r : Behavior} (hl : IsTest l) (x : Behavior) :
    app (branchTest l r) (inl x) = app l x := by
  rw [branchTest_apply, inl_apply, (rawSemi_fixed_iff _).mpr (hl.isSemi x)]

theorem branchTest_inr {l r : Behavior} (hr : IsTest r) (x : Behavior) :
    app (branchTest l r) (inr x) = app r x := by
  rw [branchTest_apply, inr_apply, (rawSemi_fixed_iff _).mpr (hr.isSemi x)]

theorem branchTest_k {l r : Behavior} (hl : IsSemi l) : app (branchTest l r) K = l := by
  rw [branchTest_apply, k_apply, (rawSemi_fixed_iff _).mpr hl]

/-- A total sum has one constructor and one total payload. -/
def sum {α β : Type} (a : Testable α) (b : Testable β) : Testable (Sum α β) where
  cast := sumType a.cast b.cast
  test := branchTest a.test b.test
  encode := Sum.elim (inl ∘ a.encode) (inr ∘ b.encode)
  isClosure := closure_intersection _ _
  isTest := isTest_branchTest _ _
  test_bot := branchTest_bot _ _
  test_top := branchTest_top _ _
  total_iff x := by
    constructor
    · rintro ⟨hf, hp⟩
      unfold Passes at hp
      rcases (sumType_fixed_iff a.isClosure b.isClosure).mp hf with
        rfl | rfl | ⟨u, rfl, hu⟩ | ⟨v, rfl, hv⟩
      · rw [branchTest_top] at hp
        exact (Verdict.identity_ne_top hp.symm).elim
      · rw [branchTest_bot] at hp
        exact (identity_ne_bot hp.symm).elim
      · rw [branchTest_inl a.isTest] at hp
        obtain ⟨i, rfl⟩ := (a.total_iff _).mp ⟨hu, hp⟩
        exact ⟨Sum.inl i, rfl⟩
      · rw [branchTest_inr b.isTest] at hp
        obtain ⟨j, rfl⟩ := (b.total_iff _).mp ⟨hv, hp⟩
        exact ⟨Sum.inr j, rfl⟩
    · rintro ⟨i | j, rfl⟩
      · refine ⟨(sumType_fixed_iff a.isClosure b.isClosure).mpr
          (Or.inr (Or.inr (Or.inl ⟨_, rfl, (a.total_encode i).1⟩))), ?_⟩
        change Passes (branchTest a.test b.test) (inl (a.encode i))
        rw [Passes, branchTest_inl a.isTest]
        exact (a.total_encode i).2
      · refine ⟨(sumType_fixed_iff a.isClosure b.isClosure).mpr
          (Or.inr (Or.inr (Or.inr ⟨_, rfl, (b.total_encode j).1⟩))), ?_⟩
        change Passes (branchTest a.test b.test) (inr (b.encode j))
        rw [Passes, branchTest_inr b.isTest]
        exact (b.total_encode j).2

theorem sum_inl_total {α β : Type} (a : Testable α) (b : Testable β) {x : Behavior}
    (h : a.Total x) : (a.sum b).Total (inl x) := by
  obtain ⟨u, rfl⟩ := (a.total_iff _).mp h
  exact (a.sum b).total_encode (Sum.inl u)

theorem sum_inr_total {α β : Type} (a : Testable α) (b : Testable β) {x : Behavior}
    (h : b.Total x) : (a.sum b).Total (inr x) := by
  obtain ⟨u, rfl⟩ := (b.total_iff _).mp h
  exact (a.sum b).total_encode (Sum.inr u)

theorem sum_total_cases {α β : Type} (a : Testable α) (b : Testable β) {x : Behavior}
    (hx : (a.sum b).Total x) : (∃ u, x = inl u ∧ a.Total u) ∨ (∃ v, x = inr v ∧ b.Total v) := by
  obtain ⟨i | j, rfl⟩ := ((a.sum b).total_iff _).mp hx
  · exact Or.inl ⟨_, rfl, a.total_encode i⟩
  · exact Or.inr ⟨_, rfl, b.total_encode j⟩

/-- Rebuild an optional value after applying `a` to its payload. -/
def maybeMapProgram : Behavior := lam2 (v0 ⋆ cst K ⋆
  (cst (Algebra.denote .b) ⋆ cst (Algebra.denote .inr) ⋆ v1))

def maybeMap (a : Behavior) : Behavior := app maybeMapProgram a

theorem maybeMap_apply (a x : Behavior) :
    app (maybeMap a) x = app (app x K) (Algebra.comp (Algebra.denote .inr) a) := by
  unfold maybeMap maybeMapProgram
  beta

def maybeType (a : Behavior) : Behavior := intersection maybeCast (maybeMap a)

theorem maybeType_fixed_iff {a x : Behavior} (ha : IsClosure a) :
    app (maybeType a) x = x ↔ x = TOP ∨ x = ⊥ ∨ x = K ∨
      ∃ v, x = inr v ∧ app a v = v := by
  rw [maybeType, refine_fixed_iff closure_maybeCast]
  constructor
  · rintro ⟨hf, hm⟩
    rcases (maybeCast_fixed_iff _).mp hf with rfl | rfl | ⟨v, rfl⟩ | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [maybeMap_apply, inr_apply, Observation.Behavior.comp_apply] at hm
      change inr (app a v) ≤ inr v at hm
      have hv := app_mono (app_mono hm (le_refl I)) (le_refl I)
      simp only [inr_apply, Observation.Behavior.identity_apply] at hv
      exact Or.inr (Or.inr (Or.inr ⟨v, rfl, hv.antisymm (ha.extensive _)⟩))
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl | ⟨v, rfl, hv⟩)
    · exact ⟨maybeCast_top, _root_.le_top⟩
    · refine ⟨maybeCast_bot, ?_⟩
      rw [maybeMap_apply, bot_apply, bot_apply]
    · refine ⟨maybeCast_k, ?_⟩
      rw [maybeMap_apply, k_apply]
    · refine ⟨maybeCast_inr _, ?_⟩
      rw [maybeMap_apply, inr_apply, Observation.Behavior.comp_apply, hv]
      exact le_rfl

/-- Optional values are either the nullary constructor or one total payload. -/
def maybe {α : Type} (a : Testable α) : Testable (Option α) where
  cast := maybeType a.cast
  test := branchTest I a.test
  encode := fun o => o.elim K (inr ∘ a.encode)
  isClosure := closure_intersection _ _
  isTest := isTest_branchTest _ _
  test_bot := branchTest_bot _ _
  test_top := branchTest_top _ _
  total_iff x := by
    constructor
    · rintro ⟨hf, hp⟩
      unfold Passes at hp
      rcases (maybeType_fixed_iff a.isClosure).mp hf with rfl | rfl | rfl | ⟨v, rfl, hv⟩
      · rw [branchTest_top] at hp
        exact (Verdict.identity_ne_top hp.symm).elim
      · rw [branchTest_bot] at hp
        exact (identity_ne_bot hp.symm).elim
      · exact ⟨none, rfl⟩
      · rw [branchTest_inr a.isTest] at hp
        obtain ⟨i, rfl⟩ := (a.total_iff _).mp ⟨hv, hp⟩
        exact ⟨some i, rfl⟩
    · rintro ⟨(_ | i), rfl⟩
      · exact ⟨(maybeType_fixed_iff a.isClosure).mpr (Or.inr (Or.inr (Or.inl rfl))),
          branchTest_k (Or.inr (Or.inl rfl))⟩
      · refine ⟨(maybeType_fixed_iff a.isClosure).mpr
          (Or.inr (Or.inr (Or.inr ⟨_, rfl, (a.total_encode i).1⟩))), ?_⟩
        change Passes (branchTest I a.test) (inr (a.encode i))
        rw [Passes, branchTest_inr a.isTest]
        exact (a.total_encode i).2

theorem maybe_none_total {α : Type} (a : Testable α) : a.maybe.Total K :=
  a.maybe.total_encode none

theorem maybe_some_total {α : Type} (a : Testable α) {x : Behavior}
    (h : a.Total x) : a.maybe.Total (inr x) := by
  obtain ⟨u, rfl⟩ := (a.total_iff _).mp h
  exact a.maybe.total_encode (some u)

theorem maybe_total_cases {α : Type} (a : Testable α) {x : Behavior} (hx : a.maybe.Total x) :
    x = K ∨ ∃ u, x = inr u ∧ a.Total u := by
  obtain ⟨(_ | u), rfl⟩ := (a.maybe.total_iff _).mp hx
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl, a.total_encode u⟩

end Hstar.TestingLogic.Testable
