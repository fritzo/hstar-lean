module

public import Hstar.ForMathlib.MarkovMixing
public import Hstar.ForMathlib.MarkovProductEntropy
import Hstar.ForMathlib.MarkovComparison
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field

/-!
# Entropy decay for a half-lazy finite chain

The Jensen gap of the function `x * log x` controls the squared difference
of two square roots. On a lazy step this gives entropy decrease controlled
by the Dirichlet energy of the square root of the density.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

private noncomputable def phi (x : ℝ) : ℝ := x * Real.log x

private theorem log_tangent_sq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (s - t) ^ 2 ≤ phi (s ^ 2) - s ^ 2 * Real.log (t ^ 2) - s ^ 2 + t ^ 2 := by
  by_cases zero : s = 0
  · simp [zero, phi]
  have lower := mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log (div_nonneg hs ht.le)) ht.le
  rw [Real.log_div zero ht.ne'] at lower
  have left : t * (s / t - 1) = s - t := by rw [mul_sub, mul_div_cancel₀ _ ht.ne', mul_one]
  have right : t * (s / t * (Real.log s - Real.log t)) = s * (Real.log s - Real.log t) := by
    rw [← mul_assoc, mul_div_cancel₀ _ ht.ne']
  rw [left, right] at lower
  have scale := mul_le_mul_of_nonneg_left lower (show 0 ≤ 2 * s by positivity)
  unfold phi
  rw [Real.log_pow, Real.log_pow]
  push_cast
  nlinarith only [scale]

private theorem log_tangent {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    (Real.sqrt x - Real.sqrt m) ^ 2 ≤ phi x - x * Real.log m - x + m := by
  simpa only [Real.sq_sqrt hx, Real.sq_sqrt hm.le] using
    log_tangent_sq (Real.sqrt_nonneg x) (Real.sqrt_pos.mpr hm)

private theorem pair_jensen_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 / 4 ≤ (phi x + phi y) / 2 - phi ((x + y) / 2) := by
  let m := (x + y) / 2
  by_cases hm : 0 < m
  · have sum := add_le_add (log_tangent hx hm) (log_tangent hy hm)
    change _ ≤ (phi x + phi y) / 2 - phi m
    have normal : (phi x - x * Real.log m - x + m) + (phi y - y * Real.log m - y + m) =
        phi x + phi y - 2 * phi m := by
      unfold phi
      dsimp [m]
      ring
    rw [normal] at sum
    nlinarith only [sum, sq_nonneg (Real.sqrt x + Real.sqrt y - 2 * Real.sqrt m)]
  · have xz : x = 0 := by dsimp [m] at hm; linarith
    have yz : y = 0 := by dsimp [m] at hm; linarith
    simp [xz, yz, phi]

variable {α : Type*} [Fintype α] (C : ReversibleChain α)

private theorem applyKernel_avg_const (r : ℝ) (f : α → ℝ) (x : α) :
    C.applyKernel (fun y => (r + f y) / 2) x = (r + C.applyKernel f x) / 2 := by
  unfold applyKernel
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, C.kernel_sum, one_mul]

private theorem point_entropy_loss (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (x : α) :
    phi (C.lazyStep f x) + C.applyKernel (fun y => (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2 / 4) x ≤
      (phi (f x) + C.applyKernel (fun y => phi (f y)) x) / 2 := by
  let a (y : α) := (f x + f y) / 2
  have jensen := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := C.kernel x) (p := a)
    (fun y _ => C.kernel_nonneg x y) (C.kernel_sum x) (fun y _ => by
      change 0 ≤ (f x + f y) / 2
      exact div_nonneg (add_nonneg (hf x) (hf y)) (by norm_num))
  simp only [smul_eq_mul] at jensen
  change phi (C.applyKernel a x) ≤ C.applyKernel (fun y => phi (a y)) x at jensen
  rw [show C.applyKernel a x = C.lazyStep f x by
    rw [show C.applyKernel a x = _ from C.applyKernel_avg_const (f x) f x, lazyStep]
    ring] at jensen
  have scalar := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    mul_le_mul_of_nonneg_left (pair_jensen_gap (hf x) (hf y)) (C.kernel_nonneg x y)
  simp only [mul_sub, Finset.sum_sub_distrib] at scalar
  rw [show (∑ y, C.kernel x y * ((phi (f x) + phi (f y)) / 2)) =
    (phi (f x) + C.applyKernel (fun y => phi (f y)) x) / 2 from
      C.applyKernel_avg_const (phi (f x)) (fun y => phi (f y)) x] at scalar
  change C.applyKernel (fun y => (Real.sqrt (f x) - Real.sqrt (f y)) ^ 2 / 4) x ≤
      (phi (f x) + C.applyKernel (fun y => phi (f y)) x) / 2 - C.applyKernel (fun y => phi (a y)) x at scalar
  linarith

/-- Energy dissipation for the entropy of a nonnegative density under the
half-lazy walk. For a density of mean one this is relative entropy. -/
theorem densityEntropy_lazyStep_le (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    C.densityEntropy (C.lazyStep f) ≤ C.densityEntropy f -
      C.dirichlet (fun x => Real.sqrt (f x)) (fun x => Real.sqrt (f x)) / 2 := by
  let g (x : α) := Real.sqrt (f x)
  let loss (x : α) := C.applyKernel (fun y => (g x - g y) ^ 2 / 4) x
  have bound := C.mean_mono (C.point_entropy_loss f hf)
  have mean_add (u v : α → ℝ) : C.mean (fun x => u x + v x) = C.mean u + C.mean v := by
    simp only [mean, mul_add, Finset.sum_add_distrib]
  change C.mean (fun x => phi (C.lazyStep f x) + loss x) ≤
      C.mean (fun x => (phi (f x) + C.applyKernel (fun y => phi (f y)) x) / 2) at bound
  rw [show (fun x => (phi (f x) + C.applyKernel (fun y => phi (f y)) x) / 2) =
    (fun x => (1 / 2) * (phi (f x) + C.applyKernel (fun y => phi (f y)) x)) by
      funext x
      ring] at bound
  rw [mean_add, mean_scale, mean_add, C.mean_applyKernel] at bound
  have meanLoss : C.mean loss = C.dirichlet g g / 2 := by
    simp only [loss, mean, applyKernel, dirichlet, ← sq, Finset.mul_sum, ← mul_div_assoc,
      ← mul_assoc, C.mass_mul_kernel, ← Finset.sum_div]
    ring
  rw [meanLoss] at bound
  change C.mean (fun x => phi (C.lazyStep f x)) - C.mean (C.lazyStep f) * Real.log (C.mean (C.lazyStep f)) ≤
    C.mean (fun x => phi (f x)) - C.mean f * Real.log (C.mean f) - C.dirichlet g g / 2
  rw [C.mean_lazyStep]
  linarith

/-- A log-Sobolev lower bound gives relative-entropy decay for the lazy walk. -/
theorem densityEntropy_iterate_lazyStep_le {a : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ 2)
    (bound : (a : EReal) ≤ C.logSobolevConst) (n : ℕ) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    C.densityEntropy (C.lazyStep^[n] f) ≤ (1 - a / 2) ^ n * C.densityEntropy f := by
  have nonneg (j : ℕ) (x : α) : 0 ≤ C.lazyStep^[j] f x := by
    induction j generalizing x with
    | zero => exact hf x
    | succ j ih =>
      rw [Function.iterate_succ_apply', lazyStep]
      exact mul_nonneg (by norm_num) (add_nonneg (ih x) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (C.kernel_nonneg x y) (ih y)))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    let h := C.lazyStep^[n] f
    have first := C.densityEntropy_lazyStep_le h (nonneg n)
    have energy := (C.le_logSobolevConst_iff ha).mp bound (fun x => Real.sqrt (h x))
    rw [C.entropy_eq_densityEntropy] at energy
    rw [show (fun x => (Real.sqrt (h x)) ^ 2) = h from funext fun x => Real.sq_sqrt (nonneg n x)] at energy
    have oneStep : C.densityEntropy (C.lazyStep h) ≤ (1 - a / 2) * C.densityEntropy h := by
      linarith [show (1 - a / 2) * C.densityEntropy h =
        C.densityEntropy h - a * C.densityEntropy h / 2 by ring]
    exact oneStep.trans (mul_le_mul_of_nonneg_left ih (by linarith))

theorem densityTotalVariation_sq_le_densityEntropy {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (norm : C.mean f = 1) : C.densityTotalVariation f ^ 2 ≤ C.densityEntropy f := by
  let diff (x : α) := Real.sqrt (f x) - 1
  let add (x : α) := Real.sqrt (f x) + 1
  have entropy : C.mean (fun x => diff x ^ 2) ≤ C.densityEntropy f := by
    have bound := C.mean_mono (fun x => log_tangent (hf x) (show (0 : ℝ) < 1 by norm_num))
    simp only [Real.sqrt_one, Real.log_one, mul_zero, sub_zero] at bound
    suffices C.mean (fun x => phi (f x) - f x + 1) = C.densityEntropy f by
      rwa [← this]
    unfold densityEntropy
    simp only [mean, phi, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one, C.mass_sum]
    change C.mean (fun x => phi (f x)) - C.mean f + 1 =
      C.mean (fun x => phi (f x)) - C.mean f * Real.log (C.mean f)
    simp [norm]
  have sumBound : C.mean (fun x => add x ^ 2) ≤ 4 := by
    calc
      _ ≤ C.mean (fun x => 2 * (f x + 1)) := C.mean_mono fun x => by
        have sq := Real.sq_sqrt (hf x)
        dsimp [add]
        nlinarith only [sq, sq_nonneg (Real.sqrt (f x) - 1)]
      _ = 4 := by
        rw [C.mean_scale]
        unfold mean
        simp only [mul_add, Finset.sum_add_distrib, mul_one, C.mass_sum]
        change 2 * C.mean f + 2 = 4
        rw [norm]
        norm_num
  have cauchy := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun x => C.mass x * diff x ^ 2) (g := fun x => C.mass x * add x ^ 2)
    (r := fun x => C.mass x * |f x - 1|)
    (fun x _ => mul_nonneg (C.mass_pos x).le (sq_nonneg _))
    (fun x _ => mul_nonneg (C.mass_pos x).le (sq_nonneg _)) (fun x _ => by
      have eq : f x - 1 = diff x * add x := by
        dsimp [diff, add]
        nlinarith only [Real.sq_sqrt (hf x)]
      rw [mul_pow, sq_abs, eq, mul_pow]
      exact le_of_eq (by ring))
  have loss_nonneg : 0 ≤ C.mean (fun x => diff x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (C.mass_pos x).le (sq_nonneg _)
  calc
    C.densityTotalVariation f ^ 2 ≤
        (C.mean (fun x => diff x ^ 2) * C.mean (fun x => add x ^ 2)) / 4 := by
      rw [densityTotalVariation, div_pow]
      norm_num
      exact div_le_div_of_nonneg_right cauchy (by norm_num)
    _ ≤ C.mean (fun x => diff x ^ 2) := by
      have bound := mul_le_mul_of_nonneg_left sumBound loss_nonneg
      linarith
    _ ≤ C.densityEntropy f := entropy

/-- Point mass at `start`, expressed as a density relative to stationarity. -/
noncomputable def pointDensity (start x : α) : ℝ := by
  classical
  exact if x = start then (C.mass start)⁻¹ else 0

theorem mean_pointDensity (start : α) : C.mean (C.pointDensity start) = 1 := by
  classical
  simp [mean, pointDensity, mul_ite, (C.mass_pos start).ne']

theorem densityEntropy_pointDensity (start : α) :
    C.densityEntropy (C.pointDensity start) = Real.log ((C.mass start)⁻¹) := by
  classical
  rw [densityEntropy, C.mean_pointDensity]
  simp [mean, pointDensity, mul_ite, ← mul_assoc, (C.mass_pos start).ne']

/-- Total variation from a point start after `n` steps of the half-lazy chain. -/
theorem densityTotalVariation_from_point_le {a : ℝ} (ha : 0 ≤ a) (ha₂ : a ≤ 2)
    (bound : (a : EReal) ≤ C.logSobolevConst) (n : ℕ) (start : α) :
    C.densityTotalVariation (C.lazyStep^[n] (C.pointDensity start)) ^ 2 ≤
      Real.exp (-(a / 2) * n) * Real.log ((C.mass start)⁻¹) := by
  have initial : ∀ x, 0 ≤ C.pointDensity start x := by
    intro x
    unfold pointDensity
    split
    · exact inv_nonneg.mpr (C.mass_pos start).le
    · rfl
  have valid (j : ℕ) : (∀ x, 0 ≤ C.lazyStep^[j] (C.pointDensity start) x) ∧
      C.mean (C.lazyStep^[j] (C.pointDensity start)) = 1 := by
    induction j with
    | zero => exact ⟨initial, C.mean_pointDensity start⟩
    | succ j ih =>
      simp only [Function.iterate_succ_apply', C.mean_lazyStep]
      exact ⟨fun x => mul_nonneg (by norm_num) (add_nonneg (ih.1 x) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (C.kernel_nonneg x y) (ih.1 y))), ih.2⟩
  have logNonneg : 0 ≤ Real.log ((C.mass start)⁻¹) := by
    rw [← C.densityEntropy_pointDensity]
    exact C.densityEntropy_nonneg initial
  calc
    _ ≤ C.densityEntropy (C.lazyStep^[n] (C.pointDensity start)) :=
      C.densityTotalVariation_sq_le_densityEntropy (valid n).1 (valid n).2
    _ ≤ (1 - a / 2) ^ n * Real.log ((C.mass start)⁻¹) := by
      rw [← C.densityEntropy_pointDensity]
      exact C.densityEntropy_iterate_lazyStep_le ha ha₂ bound n _ initial
    _ ≤ _ := by
      rw [mul_comm (-(a / 2)), Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) ?_ _) logNonneg
      linarith [Real.add_one_le_exp (-(a / 2))]

end Hstar.ReversibleChain
