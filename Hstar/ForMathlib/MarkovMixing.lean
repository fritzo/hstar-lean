module

import Hstar.ForMathlib.MarkovComparison
import Hstar.ForMathlib.MarkovProductEntropy
import Hstar.ForMathlib.MarkovSearch
import Mathlib.Algebra.BigOperators.Field
public import Hstar.ForMathlib.MarkovConstants

/-!
# Variance decay for a lazy reversible chain

A lazy step averages an ordinary step and holding in place. Stationarity
and the Dirichlet identity give a discrete variance contraction bound.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

variable {α : Type*} [Fintype α] (C : ReversibleChain α)

/-- Average an observable after one step from each state. -/
noncomputable def applyKernel (f : α → ℝ) (x : α) : ℝ := ∑ y, C.kernel x y * f y

theorem mean_applyKernel (f : α → ℝ) : C.mean (C.applyKernel f) = C.mean f := by
  unfold mean applyKernel
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, C.stationary]

theorem mean_sq_applyKernel_le (f : α → ℝ) :
    C.mean (fun x => (C.applyKernel f x) ^ 2) ≤ C.mean (fun x => f x ^ 2) := by
  suffices point : ∀ x : α, (C.applyKernel f x) ^ 2 ≤ C.applyKernel (fun y => f y ^ 2) x by
    exact (C.mean_mono point).trans_eq (C.mean_applyKernel _)
  intro x
  have nonneg : 0 ≤ ∑ y, C.kernel x y * (f y - C.applyKernel f x) ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (C.kernel_nonneg x y) (sq_nonneg _)
  have expand (y : α) : C.kernel x y * (f y - C.applyKernel f x) ^ 2 =
      C.kernel x y * f y ^ 2 - (2 * C.applyKernel f x) * (C.kernel x y * f y) +
        C.kernel x y * (C.applyKernel f x) ^ 2 := by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, C.kernel_sum, one_mul] at nonneg
  change 0 ≤ C.applyKernel (fun y => f y ^ 2) x - 2 * C.applyKernel f x * C.applyKernel f x +
      (C.applyKernel f x) ^ 2 at nonneg
  linarith [show 2 * C.applyKernel f x * C.applyKernel f x = 2 * (C.applyKernel f x) ^ 2 by ring]

private theorem mean_add (f g : α → ℝ) : C.mean (fun x => f x + g x) = C.mean f + C.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

/-- The averaging operator of the half-lazy chain. -/
noncomputable def lazyStep (f : α → ℝ) (x : α) : ℝ := (1 / 2) * (f x + C.applyKernel f x)

theorem mean_lazyStep (f : α → ℝ) : C.mean (C.lazyStep f) = C.mean f := by
  change C.mean (fun x => (1 / 2) * (f x + C.applyKernel f x)) = _
  rw [mean_scale, mean_add, mean_applyKernel]
  ring

/-- Detailed balance identifies the lazy averaging operator with evolution
of densities relative to the stationary law. -/
theorem mass_mul_lazyStep (f : α → ℝ) (y : α) :
    C.mass y * C.lazyStep f y = (C.mass y * f y + ∑ x, C.mass x * C.kernel x y * f x) / 2 := by
  have receive : C.mass y * C.applyKernel f y = ∑ x, C.mass x * C.kernel x y * f x := by
    unfold applyKernel
    simp only [Finset.mul_sum, ← mul_assoc, C.detailedBalance y]
  unfold lazyStep
  rw [mul_left_comm, mul_add, receive]
  ring

theorem variance_lazyStep_le (f : α → ℝ) :
    C.variance (C.lazyStep f) ≤ C.variance f - C.dirichlet f f / 2 := by
  have cross : C.dirichlet f f = C.mean (fun x => f x ^ 2) - C.mean (fun x => f x * C.applyKernel f x) := by
    rw [← mean_sub, dirichlet_eq_sum, mean]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold applyKernel
    ring
  have point (x : α) : (C.lazyStep f x) ^ 2 =
      (1 / 4) * (f x ^ 2 + (C.applyKernel f x) ^ 2 + 2 * (f x * C.applyKernel f x)) := by
    unfold lazyStep
    ring
  have square : C.mean (fun x => (C.lazyStep f x) ^ 2) =
      (1 / 4) * (C.mean (fun x => f x ^ 2) + C.mean (fun x => (C.applyKernel f x) ^ 2) +
        2 * C.mean (fun x => f x * C.applyKernel f x)) := by
    simp only [point, mean_scale, mean_add]
  rw [variance_eq_moment, variance_eq_moment, mean_lazyStep, square, cross]
  linarith [C.mean_sq_applyKernel_le f]

/-- A discrete convergence bound for iterates of the half-lazy chain. The
parameter `a` is a real lower bound on the gap of the original chain. -/
theorem variance_iterate_lazyStep_le {a : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ 2)
    (gap : (a : EReal) ≤ C.spectralGap) (n : ℕ) (f : α → ℝ) :
    C.variance (C.lazyStep^[n] f) ≤ (1 - a / 2) ^ n * C.variance f := by
  have step (g : α → ℝ) : C.variance (C.lazyStep g) ≤ (1 - a / 2) * C.variance g := by
    have energy := (C.le_spectralGap_iff ha).mp gap g
    have var := C.variance_lazyStep_le g
    linarith [show (1 - a / 2) * C.variance g = C.variance g - a * C.variance g / 2 by ring]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (step _).trans (mul_le_mul_of_nonneg_left ih (by linarith))

theorem variance_iterate_lazyStep_le_exp {a : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ 2)
    (gap : (a : EReal) ≤ C.spectralGap) (n : ℕ) (f : α → ℝ) :
    C.variance (C.lazyStep^[n] f) ≤ Real.exp (-(a / 2) * n) * C.variance f := by
  apply (C.variance_iterate_lazyStep_le ha ha₂ gap n f).trans
  apply mul_le_mul_of_nonneg_right _
    (Finset.sum_nonneg fun x _ => mul_nonneg (C.mass_pos x).le (sq_nonneg _))
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(a / 2))]) _

/-- Total variation of a probability density relative to the stationary law. -/
noncomputable def densityTotalVariation (f : α → ℝ) : ℝ := C.mean (fun x => |f x - 1|) / 2

theorem densityTotalVariation_sq_le {f : α → ℝ} (norm : C.mean f = 1) :
    C.densityTotalVariation f ^ 2 ≤ C.variance f / 4 := by
  have bound := C.sq_mean_le_mean_sq (fun x => |f x - 1|)
  simp only [sq_abs] at bound
  unfold densityTotalVariation variance
  rw [norm, div_pow]
  norm_num
  linarith

theorem densityTotalVariation_iterate_le {a : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ 2)
    (gap : (a : EReal) ≤ C.spectralGap) (n : ℕ) {f : α → ℝ} (norm : C.mean f = 1) :
    C.densityTotalVariation (C.lazyStep^[n] f) ^ 2 ≤ Real.exp (-(a / 2) * n) * C.variance f / 4 := by
  have preserved : C.mean (C.lazyStep^[n] f) = 1 := by
    induction n with
    | zero => exact norm
    | succ n ih => rw [Function.iterate_succ_apply', C.mean_lazyStep, ih]
  exact (C.densityTotalVariation_sq_le preserved).trans
    (div_le_div_of_nonneg_right (C.variance_iterate_lazyStep_le_exp ha ha₂ gap n f) (by norm_num))

private theorem mean_const (r : ℝ) : C.mean (fun _ => r) = r := by
  rw [mean, ← Finset.sum_mul, C.mass_sum, one_mul]

private theorem variance_scale (r : ℝ) (f : α → ℝ) :
    C.variance (fun x => r * f x) = r ^ 2 * C.variance f := by
  simp only [variance_eq_moment, mul_pow, mean_scale]
  ring

private theorem variance_abs_le (f : α → ℝ) : C.variance (fun x => |f x|) ≤ C.variance f := by
  rw [C.variance_eq_pair_sum, C.variance_eq_pair_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  apply mul_le_mul_of_nonneg_left _ (C.mass_pos x).le
  apply mul_le_mul_of_nonneg_left _ (C.mass_pos y).le
  exact sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub _ _)

private theorem entropy_integrand_le {x M : ℝ} (x₀ : 0 ≤ x) (xM : x ≤ M) (M₁ : 1 ≤ M) :
    x ^ 2 * Real.log (x ^ 2) - x ^ 2 + 1 ≤ (5 + 8 * Real.log M) * (x - 1) ^ 2 := by
  have hlog : 0 ≤ Real.log M := Real.log_nonneg M₁
  by_cases small : x ≤ 2
  · have logx : Real.log x ≤ x - 1 ∨ x = 0 := by
      by_cases zero : x = 0
      · exact Or.inr zero
      · exact Or.inl (Real.log_le_sub_one_of_pos (x₀.lt_of_ne' zero))
    have bound : x ^ 2 * Real.log (x ^ 2) ≤ x ^ 2 * (2 * (x - 1)) := by
      rcases logx with h | rfl
      · rw [Real.log_pow]
        push_cast
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (sq_nonneg _)
      · norm_num
    calc
      _ ≤ x ^ 2 * (2 * (x - 1)) - x ^ 2 + 1 := by linarith
      _ = (2 * x + 1) * (x - 1) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have two : 2 ≤ x := le_of_lt (lt_of_not_ge small)
    have square : x ^ 2 ≤ 4 * (x - 1) ^ 2 := by
      have bound : x ≤ 2 * (x - 1) := by linarith
      have := (sq_le_sq₀ x₀ (by linarith : 0 ≤ 2 * (x - 1))).mpr bound
      simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using this
    have logx : Real.log (x ^ 2) ≤ 2 * Real.log M := by
      rw [Real.log_pow]
      push_cast
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) xM) (by norm_num)
    have one : 1 ≤ x ^ 2 := by
      simpa only [one_pow] using (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) x₀).mpr (by linarith)
    calc
      _ ≤ x ^ 2 * (2 * Real.log M) := by
        linarith [mul_le_mul_of_nonneg_left logx (sq_nonneg x)]
      _ ≤ (4 * (x - 1) ^ 2) * (2 * Real.log M) :=
        mul_le_mul_of_nonneg_right square (by positivity)
      _ = (8 * Real.log M) * (x - 1) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- A finite-law entropy-to-variance bound of logarithmic order in the
inverse of a lower bound on the atom masses. -/
theorem entropy_le_of_min_mass {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (lower : ∀ x, p ≤ C.mass x) (f : α → ℝ) :
    C.entropy f ≤ (10 + 16 * Real.log p⁻¹) * C.variance f := by
  let m := C.mean (fun x => f x ^ 2)
  let M := p⁻¹
  have M₁ : 1 ≤ M := (one_le_inv₀ hp).mpr hp₁
  have logM := Real.log_nonneg M₁
  have m₀ : 0 ≤ m := Finset.sum_nonneg fun x _ => mul_nonneg (C.mass_pos x).le (sq_nonneg _)
  by_cases zero : m = 0
  · rw [entropy_eq_densityEntropy, C.densityEntropy_eq_mean_normalized (fun x => sq_nonneg (f x))]
    change C.mean (fun x => m * ((f x ^ 2 / m) * Real.log (f x ^ 2 / m))) ≤ _
    rw [zero]
    simp only [zero_mul, mean_const]
    exact mul_nonneg (by change 0 ≤ 10 + 16 * Real.log M; positivity)
      (Finset.sum_nonneg fun x _ => mul_nonneg (C.mass_pos x).le (sq_nonneg _))
  have mp : 0 < m := m₀.lt_of_ne' zero
  let g (x : α) := |f x| / Real.sqrt m
  have g₀ (x : α) : 0 ≤ g x := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have g_sq (x : α) : g x ^ 2 = f x ^ 2 / m := by simp only [g, div_pow, sq_abs, Real.sq_sqrt m₀]
  have norm : C.mean (fun x => g x ^ 2) = 1 := by
    simp only [g_sq, mean, ← mul_div_assoc, ← Finset.sum_div]
    exact div_self zero
  have gM (x : α) : g x ≤ M := by
    have atom : p * f x ^ 2 ≤ m :=
      (mul_le_mul_of_nonneg_right (lower x) (sq_nonneg _)).trans
        (Finset.single_le_sum (fun y _ => mul_nonneg (C.mass_pos y).le (sq_nonneg (f y))) (Finset.mem_univ x))
    have sqM : g x ^ 2 ≤ M := by
      rw [g_sq]
      have h : f x ^ 2 / m ≤ 1 / p := (div_le_div_iff₀ mp hp).mpr (by
        simpa only [one_mul, mul_comm p] using atom)
      simpa only [one_div] using h
    exact (sq_le_sq₀ (g₀ x) (by linarith)).mp (sqM.trans (by nlinarith))
  have gmean₀ : 0 ≤ C.mean g := Finset.sum_nonneg fun x _ => mul_nonneg (C.mass_pos x).le (g₀ x)
  have gmean₁ : (C.mean g) ^ 2 ≤ 1 := (C.sq_mean_le_mean_sq g).trans_eq norm
  have gmean_le : C.mean g ≤ 1 := (sq_le_sq₀ gmean₀ (by norm_num)).mp (by simpa using gmean₁)
  have aroundOne : C.mean (fun x => (g x - 1) ^ 2) ≤ 2 * C.variance g := by
    have expand (x : α) : (g x - 1) ^ 2 = g x ^ 2 - 2 * g x + 1 := by ring
    simp only [expand, mean_add, mean_sub, mean_scale, norm, mean_const, variance_eq_moment]
    linarith [show (C.mean g) ^ 2 ≤ C.mean g by
      simpa only [sq, one_mul] using mul_le_mul_of_nonneg_right gmean_le gmean₀]
  have entropyG : C.entropy g ≤ (10 + 16 * Real.log M) * C.variance g := by
    calc
      _ = C.mean (fun x => g x ^ 2 * Real.log (g x ^ 2) - g x ^ 2 + 1) := by
        simp only [entropy, mean_add, mean_sub, mean_const, norm, Real.log_one, mul_zero, sub_zero, sub_add_cancel]
      _ ≤ C.mean (fun x => (5 + 8 * Real.log M) * (g x - 1) ^ 2) :=
        C.mean_mono fun x => entropy_integrand_le (g₀ x) (gM x) M₁
      _ ≤ _ := by
        rw [mean_scale]
        calc
          _ ≤ (5 + 8 * Real.log M) * (2 * C.variance g) :=
            mul_le_mul_of_nonneg_left aroundOne (by positivity)
          _ = _ := by ring
  have rescaleEntropy : C.entropy f = m * C.entropy g := by
    rw [entropy_eq_densityEntropy, C.densityEntropy_eq_mean_normalized (fun x => sq_nonneg (f x))]
    change C.mean (fun x => m * ((f x ^ 2 / m) * Real.log (f x ^ 2 / m))) = _
    simp only [← g_sq, mean_scale, entropy, norm, Real.log_one, mul_zero, sub_zero]
  have rescaleVar : m * C.variance g = C.variance (fun x => |f x|) := by
    have eq : (fun x => |f x|) = fun x => Real.sqrt m * g x := by
      funext x
      simp only [g, mul_div_cancel₀ _ (Real.sqrt_pos.mpr mp).ne']
    rw [eq, variance_scale, Real.sq_sqrt m₀]
  rw [rescaleEntropy]
  calc
    _ ≤ m * ((10 + 16 * Real.log M) * C.variance g) := mul_le_mul_of_nonneg_left entropyG m₀
    _ = (10 + 16 * Real.log M) * C.variance (fun x => |f x|) := by rw [← rescaleVar]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (C.variance_abs_le f) (by positivity)

/-- A logarithmic-order log-Sobolev bound from domination of independent
redraw flows. The denominator uses any positive lower atom-mass bound. -/
theorem le_logSobolevConst_of_flow_lower_bound {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) (hp₁ : p ≤ 1)
    (mass : ∀ x, p ≤ C.mass x)
    (flow : ∀ x y, x ≠ y → δ * C.mass x * C.mass y ≤ C.flow x y) :
    ((δ / (10 + 16 * Real.log p⁻¹) : ℝ) : EReal) ≤ C.logSobolevConst := by
  let L := 10 + 16 * Real.log p⁻¹
  have lp : 0 < L := by
    have := Real.log_nonneg ((one_le_inv₀ hp).mpr hp₁)
    dsimp [L]
    positivity
  refine (C.le_logSobolevConst_iff (div_nonneg hδ lp.le)).2 fun f => ?_
  calc
    _ ≤ (δ / L) * (L * C.variance f) :=
      mul_le_mul_of_nonneg_left (C.entropy_le_of_min_mass hp hp₁ mass f) (div_nonneg hδ lp.le)
    _ = δ * C.variance f := by field_simp [lp.ne']
    _ ≤ _ := (C.le_spectralGap_iff hδ).mp (C.le_spectralGap_of_flow_lower_bound δ flow) f

end Hstar.ReversibleChain
