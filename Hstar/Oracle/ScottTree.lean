module

public import Hstar.TestableList
import Hstar.Pair.JoinObstruction

/-! # Structural Scott code with a testable leaf alphabet -/

@[expose] public noncomputable section

namespace Hstar.ScottTree

open Observation (Behavior)
open Observation.Behavior TypeConstruction ClosedLambda TestingLogic TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

inductive Tree (α : Type) where
  | atom (a : α)
  | node (f x : Tree α)
  deriving DecidableEq

variable {α : Type} (a : Testable α)

def code : Tree α → Behavior
  | .atom i => inl (a.encode i)
  | .node u v => inr (Algebra.pair (code u) (code v))

def rebuild := lam2 (v0 ⋆ cst (Algebra.comp (Algebra.denote .inl) a.cast) ⋆
  (cst (Algebra.denote .b) ⋆ cst (Algebra.denote .inr) ⋆ (cst prodTypeProgram ⋆ v1 ⋆ v1)))

theorem rebuild_apply (t : Behavior) : app (rebuild a) t = sumMap a.cast (prodType t t) := by
  apply ext
  intro x
  have h : app (app (rebuild a) t) x =
      app (app x (Algebra.comp (Algebra.denote .inl) a.cast))
        (Algebra.comp (Algebra.denote .inr) (app (app prodTypeProgram t) t)) := by
    unfold rebuild Algebra.comp
    beta
  rw [h, prodTypeProgram_apply, sumMap_apply]

def layer := Algebra.comp (app (Algebra.denote .intersection) sumCast) (rebuild a)
def shape := closedFixedPoint (layer a)

theorem layer_apply (t : Behavior) : app (layer a) t = sumType a.cast (prodType t t) := by
  rw [layer, Observation.Behavior.comp_apply, rebuild_apply, intersection_apply]
  rfl

theorem shape_closure : IsClosure (shape a) := isClosure_closedFixedPoint _

theorem shape_unfold : shape a = sumType a.cast (prodType (shape a) (shape a)) := by
  refine Eq.trans (closedFixedPoint_unfold_of_preserves (layer a) ?_) (layer_apply _ _)
  intro t _
  rw [layer_apply, sumType]
  exact closure_intersection _ _

theorem shape_iff (x : Behavior) : app (shape a) x = x ↔ x = TOP ∨ x = ⊥ ∨
    (∃ u, x = inl u ∧ app a.cast u = u) ∨
    (∃ v, x = inr v ∧ app (prodType (shape a) (shape a)) v = v) := by
  conv_lhs => rw [shape_unfold]
  exact sumType_fixed_iff a.isClosure (closure_intersection _ _)

def visit := lam2 (cst rawSemi ⋆ (v0 ⋆ cst a.test ⋆ (cst prodTestProgram ⋆ v1 ⋆ v1)))
def test := fixed (visit a)

theorem visit_apply (t x : Behavior) :
    app (app (visit a) t) x = app (branchTest a.test (prodTest t t)) x := by
  rw [branchTest_apply, ← prodTestProgram_apply]
  unfold visit
  beta

theorem test_apply (x : Behavior) :
    app (test a) x = app (branchTest a.test (prodTest (test a) (test a))) x := by
  conv_lhs => rw [test, fixed_unfold]
  exact visit_apply _ _ _

theorem isTest : IsTest (test a) :=
  (isTest_iff _).mpr fun x => (test_apply a x).symm ▸ (isTest_branchTest _ _).isSemi _

theorem test_bot : app (test a) ⊥ = ⊥ := by rw [test_apply, branchTest_bot]
theorem test_top : app (test a) TOP = TOP := by rw [test_apply, branchTest_top]

theorem canonical (t : Tree α) :
    app (shape a) (code a t) = code a t ∧ Passes (test a) (code a t) := by
  induction t with
  | atom i =>
    rw [code, shape_iff, Passes, test_apply, branchTest_inl a.isTest]
    exact ⟨.inr (.inr (.inl ⟨_, rfl, (a.total_encode i).1⟩)), (a.total_encode i).2⟩
  | node u v hu hv =>
    rw [code, shape_iff, Passes, test_apply, branchTest_inr (isTest_prodTest (isTest a) (isTest a))]
    exact ⟨.inr (.inr (.inr ⟨_, rfl, (prodType_fixed_iff (shape_closure a) (shape_closure a)).mpr
      (.inr ⟨_, _, rfl, hu.1, hv.1⟩)⟩)), (prodTest_pass_pair_iff (isTest a) (isTest a) _ _).mpr
      ⟨hu.2, hv.2⟩⟩

private theorem finite_test (n : ℕ) : IsTest (unfold (visit a) n) := by
  apply (isTest_iff _).mpr
  intro x
  cases n with
  | zero => rw [unfold, bot_apply]; exact .inl rfl
  | succ n =>
    rw [unfold, visit_apply]
    exact (isTest_branchTest _ _).isSemi _

private theorem read_tree (n : ℕ) (x : Behavior) (hx : app (shape a) x = x)
    (hp : Passes (unfold (visit a) n) x) : ∃ t, x = code a t := by
  induction n generalizing x with
  | zero => exact (identity_ne_bot (hp.symm.trans (bot_apply _))).elim
  | succ n ih =>
    rw [Passes, unfold, visit_apply] at hp
    rcases (shape_iff a x).mp hx with rfl | rfl | ⟨u, rfl, hu⟩ | ⟨v, rfl, hv⟩
    · rw [branchTest_top] at hp
      exact (Verdict.identity_ne_top hp.symm).elim
    · rw [branchTest_bot] at hp
      exact (identity_ne_bot hp.symm).elim
    · rw [branchTest_inl a.isTest] at hp
      obtain ⟨i, rfl⟩ := (a.total_iff u).mp ⟨hu, hp⟩
      exact ⟨.atom i, rfl⟩
    · have ht := finite_test a n
      rw [branchTest_inr (isTest_prodTest ht ht)] at hp
      rcases (prodType_fixed_iff (shape_closure a) (shape_closure a)).mp hv with
        rfl | ⟨f, y, rfl, hf, hy⟩
      · cases n with
        | zero =>
          simp only [unfold, prodTest, testAnd_apply, fieldTest_apply, bot_apply, sup_idem] at hp
          exact (identity_ne_bot hp.symm).elim
        | succ n =>
          have hh : app (unfold (visit a) (n+1)) TOP = TOP := by
            rw [unfold, visit_apply, branchTest_top]
          rw [prodTest_top_of hh hh] at hp
          exact (Verdict.identity_ne_top hp.symm).elim
      · obtain ⟨hl, hr⟩ := (prodTest_pass_pair_iff ht ht f y).mp hp
        obtain ⟨l, rfl⟩ := ih f hf hl
        obtain ⟨r, rfl⟩ := ih y hy hr
        exact ⟨.node l r, rfl⟩

theorem shape_total (x : Behavior) (hx : app (shape a) x = x) (hp : Passes (test a) x) :
    ∃ t, x = code a t := by
  by_contra hn
  have h (n : ℕ) : app (unfold (visit a) n) x ≤ ⊥ := by
    have hl := app_mono (unfold_le_fixed (visit a) n) (le_refl x)
    rw [show app (fixed (visit a)) x = I from hp] at hl
    rcases (finite_test a n).isSemi x with h | h | h
    · exact h.le
    · exact (hn (read_tree a n x hx h)).elim
    · rw [h] at hl
      exact (Verdict.identity_ne_top (top_le_iff.mp hl)).elim
  exact identity_ne_bot (hp.symm.trans (le_bot_iff.mp ((fixed_app_le_iff_unfold _ _ _).mpr h)))

def reject := lam1 (cst (test a) ⋆ v0 ⋆ cst ⊥)
def cast := intersection (shape a) (reject a)

theorem cast_iff (x : Behavior) : app (cast a) x = x ↔
    app (shape a) x = x ∧ app (app (test a) x) ⊥ ≤ x := by
  have h : app (reject a) x = app (app (test a) x) ⊥ := by unfold reject; beta
  rw [cast, refine_fixed_iff (shape_closure a), h]

def data : Testable (Tree α) where
  cast := cast a
  test := test a
  encode := code a
  isClosure := closure_intersection _ _
  isTest := isTest a
  test_bot := test_bot a
  test_top := test_top a
  total_iff x := by
    rw [cast_iff]
    constructor
    · exact fun h => shape_total a x h.1.1 h.2
    · rintro ⟨t, rfl⟩
      obtain ⟨hc, hp⟩ := canonical a t
      exact ⟨⟨hc, by rw [show app (test a) (code a t) = I from hp, Observation.Behavior.identity_apply]; exact bot_le⟩, hp⟩

end Hstar.ScottTree
