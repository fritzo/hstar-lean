module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite probability laws on arbitrary carriers

A law is identified by its expectations. The certificate of finite generation
is a proposition, so different sampling procedures can give the same law.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {X Y : Type}

/-- Expectations built from point masses and finite convex combinations. -/
inductive FiniteLaw : ((X → ℝ) → ℝ) → Prop
  | point (x : X) : FiniteLaw (fun f => f x)
  | mix {u v : (X → ℝ) → ℝ} (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
      (hu : FiniteLaw u) (hv : FiniteLaw v) :
      FiniteLaw (fun f => (1 - p) * u f + p * v f)

/-- A finitely supported probability distribution. -/
@[ext] structure Law (X : Type) where
  expect : (X → ℝ) → ℝ
  finite : FiniteLaw expect

namespace Law

def point (x : X) : Law X := ⟨_, .point x⟩

def mix (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (u v : Law X) : Law X :=
  ⟨_, .mix p hp u.finite v.finite⟩

def bind (u : Law X) (k : X → Law Y) : Law Y where
  expect f := u.expect fun x => (k x).expect f
  finite := by
    obtain ⟨e, h⟩ := u
    change FiniteLaw (fun f => e fun x => (k x).expect f)
    induction h with
    | point x => exact (k x).finite
    | mix p hp _ _ ih jh => exact .mix p hp ih jh

def map (u : Law X) (q : X → Y) : Law Y := u.bind fun x => point (q x)

theorem expect_map (u : Law X) (q : X → Y) (f : Y → ℝ) :
    (u.map q).expect f = u.expect fun x => f (q x) := rfl

@[simp] theorem expect_const (u : Law X) (c : ℝ) : u.expect (fun _ => c) = c := by
  obtain ⟨e, h⟩ := u
  change e _ = _
  induction h with
  | point => rfl
  | mix p _ _ _ ih jh => simp only [ih, jh, sub_mul, one_mul, sub_add_cancel]

theorem mono (u : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : u.expect f ≤ u.expect g := by
  obtain ⟨e, he⟩ := u
  change e f ≤ e g
  induction he with
  | point x => exact h x
  | mix p hp _ _ ih jh =>
    exact add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left jh hp.1)

open Classical in
def mass (u : Law X) (x : X) : ℝ := u.expect fun y => if y = x then 1 else 0

theorem mass_nonneg (u : Law X) (x : X) : 0 ≤ u.mass x := by
  calc
    _ = u.expect (fun _ => 0) := (u.expect_const _).symm
    _ ≤ _ := u.mono fun y => by split <;> simp

/-- Any sufficiently large finite set computes every expectation exactly. -/
theorem finite_sum (u : Law X) :
    ∃ s : Finset X, ∀ t : Finset X, s ⊆ t → ∀ f : X → ℝ,
      u.expect f = ∑ x ∈ t, u.mass x * f x := by
  obtain ⟨e, h⟩ := u
  classical
  unfold mass
  simp only
  induction h with
  | point x =>
    refine ⟨{x}, fun t ht f => ?_⟩
    simp [ite_mul, Finset.singleton_subset_iff.mp ht]
  | @mix u v p _ _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨r, hr⟩ := jh
    refine ⟨s ∪ r, fun t ht f => ?_⟩
    dsimp only
    rw [hs t (Finset.subset_union_left.trans ht) f, hr t (Finset.subset_union_right.trans ht) f]
    simp only [Finset.mul_sum, ← mul_assoc, Finset.sum_add_distrib, add_mul]

theorem finite_support (u : Law X) : (Function.support u.mass).Finite := by
  obtain ⟨s, hs⟩ := u.finite_sum
  apply s.finite_toSet.subset
  intro x hx
  by_contra h
  apply hx
  unfold mass
  rw [hs s (by rfl)]
  exact Finset.sum_eq_zero fun y hy => by
    have hne : y ≠ x := fun e => h (e ▸ hy)
    simp [hne]

theorem total (u : Law X) : ∃ s : Finset X, ∀ t : Finset X, s ⊆ t → ∑ x ∈ t, u.mass x = 1 := by
  obtain ⟨s, hs⟩ := u.finite_sum
  exact ⟨s, fun t ht => by simpa using (hs t ht fun _ => 1).symm⟩

end Law
end Hstar.Diffusion.Quadratic
