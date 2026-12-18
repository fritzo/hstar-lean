module

import Hstar.Diffusion.Quadratic.Mass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Hstar.Diffusion.Quadratic.Evolution

/-!
# Lower expectations for the normalized dynamics
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

open Filter Topology

variable (G : Grammar A B) (M : Algebra A B X)

/-- Keep only samples resolved strictly above the time boundary. This is
an auxiliary lower bound, with zero contribution from unresolved samples. -/
def cut : ℕ → (X → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, f => (1 - G.p) * (reset G M).expect f +
      G.p * G.operations.expect (fun b => cut n fun x => cut n fun y => f (M.op b x y))

theorem cut_mono (n : ℕ) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    cut G M n f ≤ cut G M n g := by
  induction n generalizing f g with
  | zero => exact le_rfl
  | succ n ih =>
    rw [cut, cut]
    exact add_le_add (mul_le_mul_of_nonneg_left (Law.mono _ h) (sub_nonneg.mpr G.valid.2))
      (mul_le_mul_of_nonneg_left (G.operations.mono fun b =>
        ih fun x => ih fun y => h _) G.valid.1)

theorem cut_mul (n : ℕ) (f : X → ℝ) (c : ℝ) :
    cut G M n (fun x => f x * c) = cut G M n f * c := by
  have mul {Y : Type} (u : Law Y) (g : Y → ℝ) :
      u.expect (fun y => g y * c) = u.expect g * c := by
    obtain ⟨s, hs⟩ := u.finite_sum
    simp only [hs s (by rfl), Finset.sum_mul, mul_assoc]
  induction n generalizing f with
  | zero => simp [cut]
  | succ n ih =>
    simp only [cut, ih, mul]
    ring

theorem cut_add (n : ℕ) (f g : X → ℝ) :
    cut G M n (fun x => f x + g x) = cut G M n f + cut G M n g := by
  induction n generalizing f g with
  | zero => simp [cut]
  | succ n ih =>
    simp only [cut, ih, Law.expect_add]
    ring

@[simp] theorem cut_zero (n : ℕ) : cut G M n (fun _ => 0) = 0 := by
  simpa using cut_mul G M n (fun _ => 0) 0

theorem cut_nonneg (n : ℕ) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ cut G M n f := by
  rw [← cut_zero G M n]
  exact cut_mono G M n h

theorem cut_increasing {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    Monotone (fun n => cut G M n f) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing f with
  | zero => exact cut_nonneg G M 1 h
  | succ n ih =>
    conv_lhs => rw [cut]
    conv_rhs => rw [cut]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (G.operations.mono fun b => ?_) G.valid.1)
    exact (ih (fun x => cut_nonneg G M n (fun y => h (M.op b x y)))).trans
      (cut_mono G M _ fun x => ih fun y => h _)

theorem cut_le (n : ℕ) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    cut G M n f ≤ (evolve G M n).expect f := by
  induction n generalizing f with
  | zero =>
    change 0 ≤ _
    rw [← (evolve G M 0).expect_const 0]
    exact Law.mono _ h
  | succ n ih =>
    rw [cut, evolve, expect_step]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (G.operations.mono fun b => ?_) G.valid.1)
    exact (ih (fun x => cut_nonneg G M n (fun y => h (M.op b x y)))).trans
      (Law.mono _ fun x => ih fun y => h _)

open Classical in
def atom (x : X) : X → ℝ := fun y => if y = x then 1 else 0

theorem atom_nonneg (x y : X) : 0 ≤ atom x y := by unfold atom; split <;> simp

/-- A finite sum over the support of the normalized iterate suffices. -/
theorem cut_sum (n : ℕ) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ s : Finset X, cut G M n f = ∑ x ∈ s, cut G M n (atom x) * f x := by
  classical
  obtain ⟨s, hs⟩ := (evolve G M n).finite_sum
  let g := fun y => ∑ x ∈ s, atom x y * f x
  have he : ∀ y, g y = if y ∈ s then f y else 0 := by
    intro y
    simp [g, atom, ite_mul]
  have h : ∀ y, 0 ≤ f y - g y := by
    intro y
    rw [he]
    split <;> simp [hf]
  have hz : (evolve G M n).expect (fun y => f y - g y) = 0 := by
    rw [hs s (by rfl)]
    exact Finset.sum_eq_zero fun y hy => by simp [he, hy]
  have eq := le_antisymm ((cut_le G M n h).trans_eq hz) (cut_nonneg G M n h)
  refine ⟨s, ?_⟩
  have aux (t : Finset X) : cut G M n (fun y => ∑ x ∈ t, atom x y * f x) =
      ∑ x ∈ t, cut G M n (atom x) * f x := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih => simp only [Finset.sum_insert hx, cut_add, cut_mul, ih]
  rw [← aux]
  have hh := cut_add G M n (fun y => f y - g y) g
  simpa only [sub_add_cancel, eq, zero_add] using hh

end Hstar.Diffusion.Quadratic
