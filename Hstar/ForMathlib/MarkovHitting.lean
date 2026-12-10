module

public import Hstar.ForMathlib.MarkovQuotient
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity.Basic

/-!
# Hitting-time equations on reversible quotients

For a target made up of whole fibers of a surjection, the quotient solution
is the energy projection of the original solution onto class functions.
The identity compares means under the two stationary probability laws.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β] (C : ReversibleChain α)

theorem dirichlet_nonneg (f : α → ℝ) : 0 ≤ C.dirichlet f f :=
  div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (C.flow_nonneg x y) (mul_self_nonneg _)) (by norm_num)

theorem dirichlet_symm (f g : α → ℝ) : C.dirichlet f g = C.dirichlet g f := by
  simp only [dirichlet, mul_comm (f _ - f _) (g _ - g _)]

theorem dirichlet_sub_left (f g k : α → ℝ) :
    C.dirichlet (f - g) k = C.dirichlet f k - C.dirichlet g k := by
  have expand (x y : α) :
      C.flow x y * (((f - g) x - (f - g) y) * (k x - k y)) =
      C.flow x y * ((f x - f y) * (k x - k y)) -
      C.flow x y * ((g x - g y) * (k x - k y)) := by
    simp only [Pi.sub_apply]
    ring
  simp only [dirichlet, expand, Finset.sum_sub_distrib, sub_div]

theorem dirichlet_sub_right (f g k : α → ℝ) :
    C.dirichlet f (g - k) = C.dirichlet f g - C.dirichlet f k := by
  rw [C.dirichlet_symm f, C.dirichlet_sub_left, C.dirichlet_symm g, C.dirichlet_symm k]

/-- Summation by parts for the discrete generator, using the sign for which
the Dirichlet energy is nonnegative. -/
theorem dirichlet_eq_sum (f g : α → ℝ) : C.dirichlet f g =
    ∑ x, C.mass x * (f x - ∑ y, C.kernel x y * f y) * g x := by
  have swap : (∑ x, ∑ y, C.flow x y * (f x - f y) * g y) =
      -(∑ x, ∑ y, C.flow x y * (f x - f y) * g x) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [C.flow_symm y x]
    ring
  have expand (x y : α) : C.flow x y * ((f x - f y) * (g x - g y)) =
      C.flow x y * (f x - f y) * g x - C.flow x y * (f x - f y) * g y := by ring
  calc
    _ = ∑ x, ∑ y, C.flow x y * (f x - f y) * g x := by
      simp only [dirichlet, expand, Finset.sum_sub_distrib, swap]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have step : (∑ y, C.kernel x y * (f x - f y)) =
          f x - ∑ y, C.kernel x y * f y := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, C.kernel_sum, one_mul]
      rw [← step, Finset.mul_sum, Finset.sum_mul]
      simp only [← mul_assoc, C.mass_mul_kernel]

/-- The boundary and first-step equations for the expected number of steps
to enter `target`, counting time zero as a hit. -/
def IsHittingSolution (target : Set α) (h : α → ℝ) : Prop :=
  (∀ x ∈ target, h x = 0) ∧ (∀ x ∉ target, h x = 1 + ∑ y, C.kernel x y * h y)

theorem dirichlet_eq_mean_of_hitting {target : Set α} {h g : α → ℝ}
    (hh : C.IsHittingSolution target h) (hg : ∀ x ∈ target, g x = 0) :
    C.dirichlet h g = C.mean g := by
  rw [C.dirichlet_eq_sum, mean]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ target
  · simp only [hg x hx, mul_zero]
  · rw [show h x - ∑ y, C.kernel x y * h y = 1 by rw [hh.2 x hx]; ring, mul_one]

/-- The stationary mean saving is the energy of the difference of the solutions.
The hypotheses specify solutions of the two finite first-step systems. -/
theorem hitting_mean_sub_quotient (q : α → β) (hq : Function.Surjective q) {target : Set β}
    {h : α → ℝ} {H : β → ℝ} (hh : C.IsHittingSolution (q ⁻¹' target) h)
    (hH : (C.quotient q hq).IsHittingSolution target H) :
    C.mean h - (C.quotient q hq).mean H = C.dirichlet (h - (H ∘ q)) (h - (H ∘ q)) := by
  have hh' := C.dirichlet_eq_mean_of_hitting hh hh.1
  have cross : C.dirichlet h (H ∘ q) = (C.quotient q hq).mean H := by
    rw [C.quotient_mean]
    exact C.dirichlet_eq_mean_of_hitting hh fun x hx => hH.1 (q x) hx
  have hH' : C.dirichlet (H ∘ q) (H ∘ q) = (C.quotient q hq).mean H := by
    rw [← C.quotient_dirichlet q hq, (C.quotient q hq).dirichlet_eq_mean_of_hitting hH hH.1]
  rw [C.dirichlet_sub_left, C.dirichlet_sub_right, C.dirichlet_sub_right,
    C.dirichlet_symm (H ∘ q) h, hh', cross, hH', sub_self, sub_zero]

theorem quotient_hitting_mean_le (q : α → β) (hq : Function.Surjective q) {target : Set β}
    {h : α → ℝ} {H : β → ℝ} (hh : C.IsHittingSolution (q ⁻¹' target) h)
    (hH : (C.quotient q hq).IsHittingSolution target H) :
    (C.quotient q hq).mean H ≤ C.mean h := by
  rw [← sub_nonneg, C.hitting_mean_sub_quotient q hq hh hH]
  exact C.dirichlet_nonneg _

end Hstar.ReversibleChain
