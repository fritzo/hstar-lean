module

public import Hstar.TestableNat
import Hstar.Pair.JoinObstruction

/-! # Total Scott lists -/

@[expose] public noncomputable section

namespace Hstar.TestingLogic.Testable

open Observation (Behavior)
open Observation.Behavior TypeConstruction ClosedLambda

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

/-- Empty lists are the nullary branch. A nonempty list holds a pair of
its head and tail in the other branch. -/
def encodeList {α : Type} (a : Testable α) : List α → Behavior
  | [] => K
  | h :: t => inr (Algebra.pair (a.encode h) (encodeList a t))

/-- The product cast as a finite function of the two field casts. -/
def prodTypeProgram : Behavior := lam2 (cst (app (Algebra.denote .intersection) prodCast) ⋆
  (cst (lam3 (cst (Algebra.denote .pair) ⋆ (v2 ⋆ (v0 ⋆ cst K)) ⋆
    (v1 ⋆ (v0 ⋆ cst falseSelector)))) ⋆ v1 ⋆ v0))

theorem prodTypeProgram_apply (a b : Behavior) : app (app prodTypeProgram a) b = prodType a b := by
  unfold prodTypeProgram
  simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  change app (app (Algebra.denote .intersection) prodCast) _ = _
  rw [intersection_apply, prodType]
  congr 1
  apply ext
  intro x
  rw [prodMap_apply]
  change app (app (app (lam3 (cst (Algebra.denote .pair) ⋆ (v2 ⋆ (v0 ⋆ cst K)) ⋆
    (v1 ⋆ (v0 ⋆ cst falseSelector))) ) a) b) x = _
  simp only [lam3_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  rfl

def listTypeStep (a : Behavior) : Behavior := Algebra.comp natTypeStep (app prodTypeProgram a)

theorem listTypeStep_apply (a t : Behavior) :
    app (listTypeStep a) t = maybeType (prodType a t) := by
  rw [listTypeStep, Observation.Behavior.comp_apply, natTypeStep_apply, prodTypeProgram_apply]

def listType (a : Behavior) : Behavior := closedFixedPoint (listTypeStep a)

theorem listType_isClosure (a : Behavior) : IsClosure (listType a) := isClosure_closedFixedPoint _

theorem listType_unfold (a : Behavior) : listType a = maybeType (prodType a (listType a)) := by
  calc
    listType a = app (listTypeStep a) (listType a) := closedFixedPoint_unfold_of_preserves _ fun t _ => by
      rw [listTypeStep_apply, maybeType]
      exact closure_intersection _ _
    _ = maybeType (prodType a (listType a)) := listTypeStep_apply _ _

theorem listType_fixed_iff (a x : Behavior) : app (listType a) x = x ↔
    x = TOP ∨ x = ⊥ ∨ x = K ∨ ∃ p, x = inr p ∧ app (prodType a (listType a)) p = p := by
  conv_lhs => rw [listType_unfold]
  exact maybeType_fixed_iff (closure_intersection _ _)

/-- The two-field test as a finite function of the field tests. -/
def prodTestProgram : Behavior := lam2 (cst (Algebra.denote .testAnd) ⋆
  (cst (Algebra.denote .b) ⋆ v1 ⋆ cst (fieldTest I K)) ⋆
  (cst (Algebra.denote .b) ⋆ v0 ⋆ cst (fieldTest I falseSelector)))

private theorem prodTestProgram_apply (s t : Behavior) : app (app prodTestProgram s) t = prodTest s t := by
  have hs (u sel : Behavior) : Algebra.comp u (fieldTest I sel) = fieldTest u sel := by
    apply ext
    intro x
    rw [Observation.Behavior.comp_apply, fieldTest_apply, fieldTest_apply,
      Observation.Behavior.identity_apply]
  simp only [prodTestProgram, lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  change testAnd (Algebra.comp s (fieldTest I K)) (Algebra.comp t (fieldTest I falseSelector)) = _
  rw [hs, hs, prodTest]

/-- Unfold one list layer, testing both fields of the nonempty branch. -/
def listTestStep (a : Behavior) : Behavior :=
  lam2 (cst rawSemi ⋆ (v0 ⋆ cst I ⋆ (cst prodTestProgram ⋆ cst a ⋆ v1)))

theorem listTestStep_apply (a t x : Behavior) :
    app (app (listTestStep a) t) x = app (branchTest I (prodTest a t)) x := by
  rw [branchTest_apply]
  simp only [listTestStep, lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  change app rawSemi (app (app x I) (app (app prodTestProgram a) t)) = _
  rw [prodTestProgram_apply]

def listTest (a : Behavior) : Behavior := fixed (listTestStep a)

theorem listTest_apply (a x : Behavior) :
    app (listTest a) x = app (branchTest I (prodTest a (listTest a))) x := by
  conv_lhs => rw [listTest, fixed_unfold]
  exact listTestStep_apply _ _ _

theorem listTest_isTest (a : Behavior) : IsTest (listTest a) :=
  (isTest_iff _).mpr fun x => (listTest_apply a x).symm ▸ (isTest_branchTest _ _).isSemi x

theorem listTest_bot (a : Behavior) : app (listTest a) ⊥ = ⊥ := by
  rw [listTest_apply, branchTest_bot]

theorem listTest_top (a : Behavior) : app (listTest a) TOP = TOP := by
  rw [listTest_apply, branchTest_top]

theorem listTest_nil (a : Behavior) : Passes (listTest a) K := by
  rw [Passes, listTest_apply, branchTest_k (Or.inr (Or.inl rfl))]

theorem listTest_cons_iff {a : Behavior} (ha : IsTest a) (u v : Behavior) :
    Passes (listTest a) (inr (Algebra.pair u v)) ↔ Passes a u ∧ Passes (listTest a) v := by
  unfold Passes
  have ht : IsTest (prodTest a (listTest a)) :=
    (isTest_fieldTest ha _).and (isTest_fieldTest (listTest_isTest a) _)
  rw [listTest_apply, branchTest_inr ht]
  exact prodTest_pass_pair_iff ha (listTest_isTest a) u v

theorem listType_encode {α : Type} (a : Testable α) (xs : List α) :
    app (listType a.cast) (encodeList a xs) = encodeList a xs := by
  induction xs with
  | nil => exact (listType_fixed_iff _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  | cons h t ih =>
      exact (listType_fixed_iff _ _).mpr (Or.inr (Or.inr (Or.inr ⟨_, rfl,
        (prodType_fixed_iff a.isClosure (listType_isClosure _)).mpr
          (Or.inr ⟨_, _, rfl, (a.total_encode h).1, ih⟩)⟩)))

theorem listTest_encode {α : Type} (a : Testable α) (xs : List α) :
    Passes (listTest a.test) (encodeList a xs) := by
  induction xs with
  | nil => exact listTest_nil _
  | cons h t ih => exact (listTest_cons_iff a.isTest _ _).mpr ⟨(a.total_encode h).2, ih⟩

private theorem unfold_listTest_isTest (a : Behavior) (n : Nat) : IsTest (unfold (listTestStep a) n) := by
  apply (isTest_iff _).mpr
  intro x
  cases n with
  | zero => rw [unfold, bot_apply]; exact Or.inl rfl
  | succ n =>
      change IsSemi (app (app (listTestStep a) (unfold (listTestStep a) n)) x)
      rw [listTestStep_apply]
      exact (isTest_branchTest _ _).isSemi _

private theorem exists_unfold_listTest_of_pass {a x : Behavior} (h : Passes (listTest a) x) :
    ∃ n, Passes (unfold (listTestStep a) n) x := by
  by_contra! he
  have hu (n : Nat) : app (unfold (listTestStep a) n) x ≤ (⊥ : Behavior) := by
    have hle := app_mono (unfold_le_fixed (listTestStep a) n) (le_refl x)
    rw [← show listTest a = fixed (listTestStep a) from rfl, show app (listTest a) x = I from h] at hle
    rcases (unfold_listTest_isTest a n).isSemi x with h0 | h1 | h2
    · exact h0.le
    · exact (he n h1).elim
    · rw [h2] at hle
      exact (Verdict.identity_ne_top (top_le_iff.mp hle)).elim
  have hbot := (fixed_app_le_iff_unfold (listTestStep a) x ⊥).mpr hu
  exact identity_ne_bot (h.symm.trans (le_bot_iff.mp hbot))

private theorem encodeList_of_unfold {α : Type} (a : Testable α) (n : Nat) (x : Behavior)
    (hc : app (listType a.cast) x = x) (hp : Passes (unfold (listTestStep a.test) n) x) :
    ∃ xs, x = encodeList a xs := by
  induction n generalizing x with
  | zero => exact (identity_ne_bot (hp.symm.trans (bot_apply _))).elim
  | succ n ih =>
      unfold Passes at hp
      change app (app (listTestStep a.test) (unfold (listTestStep a.test) n)) x = I at hp
      rw [listTestStep_apply] at hp
      rcases (listType_fixed_iff _ _).mp hc with rfl | rfl | rfl | ⟨p, rfl, hpCast⟩
      · rw [branchTest_top] at hp
        exact (Verdict.identity_ne_top hp.symm).elim
      · rw [branchTest_bot] at hp
        exact (identity_ne_bot hp.symm).elim
      · exact ⟨[], rfl⟩
      · let r := unfold (listTestStep a.test) n
        have hr : IsTest r := unfold_listTest_isTest a.test n
        have ht : IsTest (prodTest a.test r) := (isTest_fieldTest a.isTest _).and (isTest_fieldTest hr _)
        rw [branchTest_inr ht] at hp
        rcases (prodType_fixed_iff a.isClosure (listType_isClosure _)).mp hpCast with
          rfl | ⟨u, v, rfl, hu, hv⟩
        · have hleft := a.test_top
          simp only [prodTest, testAnd_apply, fieldTest_apply, top_apply, hleft, top_sup_eq] at hp
          exact (Verdict.identity_ne_top hp.symm).elim
        · have ⟨huPass, hvPass⟩ := (prodTest_pass_pair_iff a.isTest hr u v).mp hp
          obtain ⟨y, rfl⟩ := (a.total_iff u).mp ⟨hu, huPass⟩
          obtain ⟨ys, rfl⟩ := ih v hv hvPass
          exact ⟨y :: ys, rfl⟩

theorem list_total_iff {α : Type} (a : Testable α) (x : Behavior) :
    app (listType a.cast) x = x ∧ Passes (listTest a.test) x ↔ ∃ xs, x = encodeList a xs := by
  constructor
  · rintro ⟨hc, hp⟩
    obtain ⟨n, hn⟩ := exists_unfold_listTest_of_pass hp
    exact encodeList_of_unfold a n x hc hn
  · rintro ⟨xs, rfl⟩
    exact ⟨listType_encode a xs, listTest_encode a xs⟩

def list {α : Type} (a : Testable α) : Testable (List α) where
  cast := listType a.cast
  test := listTest a.test
  encode := encodeList a
  isClosure := listType_isClosure _
  isTest := listTest_isTest _
  test_bot := listTest_bot _
  test_top := listTest_top _
  total_iff := list_total_iff a

end Hstar.TestingLogic.Testable
