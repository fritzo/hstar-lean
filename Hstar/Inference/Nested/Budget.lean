module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Nested Monte Carlo budgets under shared inner randomness

The moment bounds below concern the actual joint law. Outer replicates
may be dependent. A centered linear term and an integrable quadratic
remainder suffice for the smooth inner bias rate.
-/

@[expose] public noncomputable section

namespace Hstar.Inference.Nested

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A zero-mean first-order term removes the linear contribution to bias.
The exact response and its derivative can depend on the outer draw. -/
theorem smooth_bias {Y Z L E : Ω → ℝ} {C V m : ℝ}
    (hy : Integrable Y μ) (hz : Integrable Z μ) (hl : Integrable L μ)
    (he : Integrable (fun ω => E ω ^ 2) μ) (hc : 0 ≤ C)
    (center : ∫ ω, L ω ∂μ = 0)
    (rem : ∀ᵐ ω ∂μ, |Y ω - Z ω - L ω| ≤ C * E ω ^ 2)
    (mse : (∫ ω, E ω ^ 2 ∂μ) ≤ V / m) :
    |(∫ ω, Y ω ∂μ) - ∫ ω, Z ω ∂μ| ≤ C * V / m := by
  have h := integral_mono_ae ((hy.sub hz).sub hl).abs (he.const_mul C) rem
  have g := (abs_integral_le_integral_abs (f := fun ω => Y ω - Z ω - L ω) (μ := μ)).trans h
  rw [integral_sub (show Integrable (fun ω => Y ω - Z ω) μ from hy.sub hz) hl, integral_sub hy hz, center, sub_zero, integral_const_mul] at g
  rw [mul_div_assoc]
  exact g.trans (mul_le_mul_of_nonneg_left mse hc)

/-- A normalized weight admits a quadratic remainder when the approximate
evidence stays above a floor. The residual uses the same draws in both
numerator and denominator. -/
theorem ratio_remainder {x y u v a : ℝ} (ha : 0 < a) (hy : 0 < y) (hv : a ≤ v) :
    let r := u - x / y * v
    |u / v - x / y - r / y| ≤ (r ^ 2 + (v - y) ^ 2) / (2 * a * y) := by
  intro r
  have hp := ha.trans_le hv
  have eq : u / v - x / y - r / y = r * (y - v) / (v * y) := by
    unfold r
    field_simp
  rw [eq, abs_div, abs_of_pos (mul_pos hp hy)]
  calc
    _ ≤ |r * (y - v)| / (a * y) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos ha hy) (mul_le_mul_of_nonneg_right hv hy.le)
    _ ≤ _ := by
      rw [mul_assoc, ← div_div _ 2 (a * y), div_le_div_iff_of_pos_right (mul_pos ha hy), abs_le]
      constructor <;> nlinarith [sq_nonneg (r + (v - y)), sq_nonneg (r - (v - y))]

variable [IsProbabilityMeasure μ]

/-- Bound the mean squared error of n outer replicates with a common
mean, variance bound V and pairwise covariance upper bound D. -/
theorem outer_mse {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (m t V D : ℝ)
    (hi : ∀ i, Integrable (fun ω => X i ω - m) μ)
    (hc : ∀ i, (∫ ω, X i ω - m ∂μ) = 0)
    (hp : ∀ i j, Integrable (fun ω => (X i ω - m) * (X j ω - m)) μ)
    (cov : ∀ i j, (∫ ω, (X i ω - m) * (X j ω - m) ∂μ) ≤ if i = j then V else D) :
    (∫ ω, ((∑ i, X i ω) / n - t) ^ 2 ∂μ) ≤
      (m - t) ^ 2 + (V + (n - 1 : ℝ) * D) / n := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  let z (i : Fin n) (ω : Ω) := X i ω - m
  let r (i : Fin n) (ω : Ω) := ∑ j, z i ω * z j ω
  have ri (i : Fin n) : Integrable (r i) μ := integrable_finsetSum _ fun j _ => hp i j
  have er (i : Fin n) : (∫ ω, r i ω ∂μ) ≤ V + (n - 1 : ℝ) * D := by
    unfold r
    rw [integral_finsetSum _ (fun j _ => hp i j)]
    refine (Finset.sum_le_sum (fun j _ => cov i j)).trans_eq ?_
    have e (j : Fin n) : (if i = j then V else D) = (if i = j then V - D else 0) + D := by
      split <;> ring
    simp_rw [e, Finset.sum_add_distrib]
    simp
    ring
  have eq (ω : Ω) : ((∑ i, X i ω) / n - t) ^ 2 =
      (m - t) ^ 2 + (2 * (m - t) / n) * (∑ i, z i ω) + (∑ i, r i ω) / (n : ℝ) ^ 2 := by
    have es : ∑ i, r i ω = (∑ i, z i ω) ^ 2 := by
      simp only [r, pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [es]
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have iz : Integrable (fun ω => ∑ i, z i ω) μ := integrable_finsetSum _ fun i _ => hi i
  have ir : Integrable (fun ω => ∑ i, r i ω) μ := integrable_finsetSum _ fun i _ => ri i
  simp_rw [eq]
  have ia : Integrable (fun ω => (m - t) ^ 2 + (2 * (m - t) / n) * ∑ i, z i ω) μ :=
    (integrable_const _).add (iz.const_mul _)
  rw [integral_add ia (ir.div_const _),
    integral_add (integrable_const _) (iz.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_finsetSum _ (f := z) (fun i _ => hi i),
    integral_div, integral_finsetSum _ (fun i _ => ri i)]
  simp only [z, hc, Finset.sum_const_zero, mul_zero, add_zero]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => er i) (sq_nonneg _)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- A work budget W = n m with n outer draws and m inner draws.
V bounds outer variance, H/m bounds cross covariance and B/m bounds
absolute bias. -/
def costBound (W V H B m : ℝ) : ℝ := V * m / W + H / m + (B / m) ^ 2

/-- Separate the variance, sharing and squared bias terms. -/
theorem nested_budget {m n V H B D bias err : ℝ} (hm : 0 < m) (hn : 1 ≤ n)
    (hH : 0 ≤ H) (hd : D ≤ H / m) (hb : |bias| ≤ B / m)
    (h : err ≤ bias ^ 2 + (V + (n - 1) * D) / n) :
    err ≤ costBound (n * m) V H B m := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hsq := sq_le_sq.mpr (hb.trans (le_abs_self _))
  have hcov := (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hn)).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (div_nonneg hH hm.le))
  refine h.trans ((add_le_add hsq (div_le_div_of_nonneg_right
    (add_le_add le_rfl hcov) hn'.le)).trans_eq ?_)
  unfold costBound
  field_simp
  ring

/-- End-to-end two-level error bound. X is the approximate response,
Z the exact response at the same outer draw, L the linear term, and
E the error controlling the remainder. Only replicate zero needs a
bias calculation since every response has the same mean. -/
theorem nested_mse {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (Z L E : Ω → ℝ) {m C U V H : ℝ} (hm : 0 < m) (hc : 0 ≤ C) (hh : 0 ≤ H)
    (hi : ∀ i, Integrable (X i) μ) (hz : Integrable Z μ) (hl : Integrable L μ)
    (he : Integrable (fun ω => E ω ^ 2) μ)
    (center : ∫ ω, L ω ∂μ = 0)
    (rem : ∀ᵐ ω ∂μ, |X ⟨0, hn⟩ ω - Z ω - L ω| ≤ C * E ω ^ 2)
    (mse : (∫ ω, E ω ^ 2 ∂μ) ≤ U / m)
    (b : ℝ) (mean_eq : ∀ i, (∫ ω, X i ω ∂μ) = b)
    (hp : ∀ i j, Integrable (fun ω => (X i ω - b) * (X j ω - b)) μ)
    (cov : ∀ i j, (∫ ω, (X i ω - b) * (X j ω - b) ∂μ) ≤ if i = j then V else H / m) :
    (∫ ω, ((∑ i, X i ω) / n - ∫ ω', Z ω' ∂μ) ^ 2 ∂μ) ≤
      costBound (n * m) V H (C * U) m := by
  have bias := smooth_bias (hi ⟨0, hn⟩) hz hl he hc center rem mse
  rw [mean_eq] at bias
  have hmean (i : Fin n) : (∫ ω, X i ω - b ∂μ) = 0 := by
    rw [integral_sub (hi i) (integrable_const _), integral_const, probReal_univ, one_smul,
      mean_eq, sub_self]
  exact nested_budget hm (by exact_mod_cast hn : (1 : ℝ) ≤ n) hh le_rfl bias
    (outer_mse hn X b _ V _ (fun i => (hi i).sub (integrable_const _)) hmean hp cov)

/-- The positive solution of this cubic minimizes the continuous bound.
The result compares all positive budgets, including integer choices. -/
theorem optimal_inner {W V H B t : ℝ} (hw : 0 < W) (hh : 0 ≤ H) (ht : 0 < t)
    (balance : V * t ^ 3 = W * (H * t + 2 * B ^ 2)) {m : ℝ} (hm : 0 < m) :
    costBound W V H B t ≤ costBound W V H B m := by
  apply sub_nonneg.mp
  have eq : costBound W V H B m - costBound W V H B t =
      (m - t) ^ 2 * (H * m * t + B ^ 2 * (2 * m + t)) / (m ^ 2 * t ^ 3) := by
    unfold costBound
    field_simp
    linear_combination (m - t) * m ^ 2 * balance
  rw [eq]
  positivity

end Hstar.Inference.Nested
