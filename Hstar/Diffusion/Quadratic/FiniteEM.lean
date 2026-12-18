module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Constrained expectation-maximization with finite latent alternatives

Each alternative has a fixed nonnegative coefficient times a monomial
in positive production weights. The feasible set can impose any constraints.
This module makes no identification of that model with a diffusion limit.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

namespace FiniteEM

variable {O Z I : Type} [Fintype O] [Fintype Z] [Fintype I]

/-- The improvement bound permits zero-mass alternatives. -/
private theorem cell {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (ht : 0 < t)
    (h : 0 < a → 0 < b) :
    a/s * (Real.log b - Real.log a) ≤
      a/s * (Real.log t - Real.log s) + (b/t - a/s) := by
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz, zero_div, zero_mul, zero_mul, sub_zero, zero_add]
    exact div_nonneg hb ht.le
  have hq := h hp
  have hx := div_pos hp hs
  have hy := div_pos hq ht
  have hu := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne', Real.log_div hq.ne' ht.ne',
    Real.log_div hp.ne' hs.ne', mul_sub _ _ (1 : ℝ), mul_div_cancel₀ _ hx.ne', mul_one] at hu
  linarith

theorem log_sum_gain (a b : Z → ℝ) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (hs : 0 < ∑ z, a z) (ht : 0 < ∑ z, b z) (h : ∀ z, 0 < a z → 0 < b z) :
    ∑ z, (a z / ∑ i, a i) * (Real.log (b z) - Real.log (a z)) ≤
      Real.log (∑ z, b z) - Real.log (∑ z, a z) := by
  refine le_trans (Finset.sum_le_sum fun z _ => cell (ha z) (hb z) hs ht (h z)) ?_
  have norm (v : Z → ℝ) (hv : 0 < ∑ i, v i) : ∑ z, v z / (∑ i, v i) = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hv.ne']
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    norm a hs, norm b ht]
  simp

/-- The data, latent alternatives, production counts and optional pseudocounts
are fixed throughout one step. -/
structure Model (O Z I : Type) where
  coeff : O → Z → ℝ
  nonneg : ∀ o z, 0 ≤ coeff o z
  count : O → Z → I → ℕ
  freq : O → ℝ
  freq_nonneg : ∀ o, 0 ≤ freq o
  pseudo : I → ℝ

namespace Model

variable (D : Model O Z I) (u v : I → ℝ)

def joint (o : O) (z : Z) := D.coeff o z * ∏ i, u i ^ D.count o z i

def marginal (o : O) := ∑ z, D.joint u o z

def posterior (o : O) (z : Z) := D.joint u o z / D.marginal u o

def expected (i : I) := D.pseudo i +
  ∑ o, D.freq o * ∑ z, D.posterior u o z * (D.count o z i : ℝ)

/-- Evaluate the surrogate at v, holding posterior counts at u. -/
def auxiliary := ∑ i, D.expected u i * Real.log (v i)

def objective := (∑ i, D.pseudo i * Real.log (u i)) +
  ∑ o, D.freq o * Real.log (D.marginal u o)

omit [Fintype O] [Fintype Z] in
private theorem positive_product (hu : ∀ i, 0 < u i) (o : O) (z : Z) :
    0 < ∏ i, u i ^ D.count o z i :=
  Finset.prod_pos fun i _ => pow_pos (hu i) _

omit [Fintype O] in
private theorem posterior_gain (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (o : O) (z : Z) :
    D.posterior u o z * (Real.log (D.joint v o z) - Real.log (D.joint u o z)) =
      ∑ i, D.posterior u o z * D.count o z i * (Real.log (v i) - Real.log (u i)) := by
  by_cases hc : D.coeff o z = 0
  · simp [posterior, joint, hc]
  unfold joint
  rw [Real.log_mul hc (D.positive_product v hv o z).ne',
    Real.log_mul hc (D.positive_product u hu o z).ne', add_sub_add_left_eq_sub,
    Real.log_prod (fun i _ => (pow_pos (hv i) _).ne'),
    Real.log_prod (fun i _ => (pow_pos (hu i) _).ne'),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.log_pow, Real.log_pow]; ring

theorem gain (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hs : ∀ o, 0 < D.marginal u o) (ht : ∀ o, 0 < D.marginal v o) :
    D.auxiliary u v - D.auxiliary u u ≤ D.objective v - D.objective u := by
  have hh (w : I → ℝ) (hw : ∀ i, 0 < w i) (o : O) (z : Z) :
      0 ≤ D.joint w o z := mul_nonneg (D.nonneg _ _) (D.positive_product w hw o z).le
  have ho (o : O) :
      (∑ z, ∑ i, D.posterior u o z * D.count o z i * (Real.log (v i) - Real.log (u i))) ≤
        Real.log (D.marginal v o) - Real.log (D.marginal u o) := by
    simp_rw [← D.posterior_gain u v hu hv]
    refine log_sum_gain _ _ (hh u hu o) (hh v hv o) (hs o) (ht o) ?_
    intro z hz
    have hc : 0 < D.coeff o z := lt_of_le_of_ne (D.nonneg o z) (by
      intro he
      simp [joint, ← he] at hz)
    exact mul_pos hc (D.positive_product v hv o z)
  unfold auxiliary objective
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  simp only [expected, add_mul, Finset.sum_add_distrib]
  apply add_le_add le_rfl
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro o _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ho o) (D.freq_nonneg o))
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- Any feasible improving step suffices. No convexity or exact maximization
assumption is needed. The feasible set is held fixed during the step. -/
theorem constrained_step (feasible : Set (I → ℝ))
    (positive : ∀ w ∈ feasible, ∀ i, 0 < w i)
    (observed : ∀ w ∈ feasible, ∀ o, 0 < D.marginal w o)
    (hu : u ∈ feasible) (hv : v ∈ feasible) (h : D.auxiliary u u ≤ D.auxiliary u v) :
    D.objective u ≤ D.objective v :=
  sub_nonneg.mp ((sub_nonneg.mpr h).trans
    (D.gain u v (positive u hu) (positive v hv) (observed u hu) (observed v hv)))

end Model
end FiniteEM

end Hstar.Diffusion.Quadratic
