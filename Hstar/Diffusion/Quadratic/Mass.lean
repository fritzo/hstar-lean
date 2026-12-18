module

import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Hstar.Diffusion.Quadratic.Operator

/-!
# Mass bounds for individual nullary and binary productions
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

namespace Law

theorem expect_add (u : Law X) (f g : X → ℝ) :
    u.expect (fun x => f x + g x) = u.expect f + u.expect g := by
  obtain ⟨s, h⟩ := u.finite_sum
  simp only [h s (by rfl), mul_add, Finset.sum_add_distrib]

theorem mono_pos (u : Law X) {f g : X → ℝ} (h : ∀ x, 0 < u.mass x → f x ≤ g x) :
    u.expect f ≤ u.expect g := by
  obtain ⟨s, hs⟩ := u.finite_sum
  rw [hs s (by rfl), hs s (by rfl)]
  apply Finset.sum_le_sum
  intro x _
  rcases (u.mass_nonneg x).eq_or_lt with hz | hp
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (h x hp) hp.le

theorem mass_le_one (u : Law X) (x : X) : u.mass x ≤ 1 := by
  calc
    _ ≤ u.expect (fun _ => 1) := u.mono fun _ => by split <;> simp
    _ = _ := u.expect_const _

open Classical in
theorem expect_single (u : Law X) (x : X) (r : ℝ) :
    u.expect (fun y => if y = x then r else 0) = u.mass x * r := by
  obtain ⟨s, hs⟩ := u.finite_sum
  rw [hs (insert x s) (Finset.subset_insert _ _)]
  simp [mul_ite]

end Law

variable (G : Grammar A B) (M : Algebra A B X) (u : Law X)

theorem mass_gen_le (a : A) :
    (1 - G.p) * G.generators.mass a ≤ (step G M u).mass (M.gen a) := by
  have h : G.generators.mass a ≤ (reset G M).mass (M.gen a) := by
    unfold reset Law.mass
    rw [Law.expect_map]
    apply Law.mono
    intro y
    by_cases hy : y = a
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      split <;> simp
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr G.valid.2))
    (mul_nonneg G.valid.1 ((convolve G M u u).mass_nonneg _))

open Classical in
theorem convolve_single (b : B) (x y : X) :
    G.operations.expect (fun c => u.expect fun z => u.expect fun w =>
      if c = b ∧ z = x ∧ w = y then 1 else 0) =
      G.operations.mass b * (u.mass x * u.mass y) := by
  rw [← Law.expect_single]
  congr 1
  funext c
  by_cases hc : c = b
  · simp only [hc, true_and, ↓reduceIte]
    rw [← Law.expect_single]
    congr 1
    funext z
    by_cases hz : z = x
    · simp [hz, Law.mass]
    · simp [hz]
  · simp [hc]

theorem mass_op_le (b : B) (x y : X) :
    G.p * (G.operations.mass b * (u.mass x * u.mass y)) ≤ (step G M u).mass (M.op b x y) := by
  classical
  unfold Law.mass
  rw [expect_step]
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2)
    ((reset G M).mass_nonneg (M.op b x y))) (mul_le_mul_of_nonneg_left ?_ G.valid.1)
  change G.operations.mass b * (u.mass x * u.mass y) ≤ _
  rw [← convolve_single]
  apply Law.mono
  intro c
  apply Law.mono
  intro z
  apply Law.mono
  intro w
  split
  · next h => simp [h.1, h.2.1, h.2.2]
  · split <;> simp

end Hstar.Diffusion.Quadratic
