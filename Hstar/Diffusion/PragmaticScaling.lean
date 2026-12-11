module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Positive matrix scaling for Rational Speech Acts

At rationality one, the listener iterates in the positive diagonal scaling
family of a fixed likelihood matrix. A log scaling coordinate, anchored at one
world, has a uniform contraction in the oscillation of log differences.
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace Hstar.Diffusion.PragmaticScaling

variable {I J : Type*}

/-- An upper bound on the oscillation of a real function. -/
def OscillationBound (x : I → ℝ) (d : ℝ) : Prop := ∀ i j, |x i - x j| ≤ d

variable [Fintype J]

/-- A weighted log-sum-exp, indexed by the rows of the matrix. -/
noncomputable def logSum (A : I → J → ℝ) (x : J → ℝ) (i : I) : ℝ :=
  Real.log (∑ j, A i j * Real.exp (x j))

private theorem logSum_den_pos [Nonempty J] (A : I → J → ℝ) (pos : ∀ i j, 0 < A i j)
    (x : J → ℝ) (i : I) : 0 < ∑ j, A i j * Real.exp (x j) :=
  Finset.sum_pos (fun j _ => mul_pos (pos i j) (Real.exp_pos _)) Finset.univ_nonempty

private theorem row_derivative [Nonempty J] (A : I → J → ℝ) (pos : ∀ i j, 0 < A i j)
    (x y : J → ℝ) (i : I) (t : ℝ) :
    let z := fun s : ℝ => fun j => y j + s * (x j - y j)
    HasDerivAt (fun s => logSum A (z s) i)
      (∑ j, (A i j * Real.exp (z t j) / (∑ k, A i k * Real.exp (z t k))) * (x j - y j)) t := by
  dsimp only
  let z (s : ℝ) (j : J) := y j + s * (x j - y j)
  have line (j : J) : HasDerivAt (fun s => z s j) (x j - y j) t := by
    simpa only [z, id_eq, one_mul] using ((hasDerivAt_id t).mul_const (x j - y j)).const_add (y j)
  have den : HasDerivAt (fun s => ∑ j, A i j * Real.exp (z s j))
      (∑ j, A i j * (Real.exp (z t j) * (x j - y j))) t :=
    HasDerivAt.fun_sum fun j _ => (line j).exp.const_mul (A i j)
  change HasDerivAt (fun s => logSum A (z s) i) _ t
  unfold logSum
  convert den.log (logSum_den_pos A pos (z t) i).ne' using 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mean_diff_le [Nonempty J] {p q common v : J → ℝ} {c d : ℝ}
    (common_sum : ∑ j, common j = 1) (psum : ∑ j, p j = 1) (qsum : ∑ j, q j = 1)
    (p_ge : ∀ j, c * common j ≤ p j) (q_ge : ∀ j, c * common j ≤ q j)
    (bound : OscillationBound v d) :
    |(∑ j, p j * v j) - ∑ j, q j * v j| ≤ (1 - c) * d := by
  obtain ⟨j₀, _, minimal⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  have range (j : J) : 0 ≤ v j - v j₀ ∧ v j - v j₀ ≤ d :=
    ⟨sub_nonneg.mpr (minimal j (Finset.mem_univ _)), (le_abs_self _).trans (bound j j₀)⟩
  have centered (w : J → ℝ) (wsum : ∑ j, w j = 1) :
      ∑ j, (w j - c * common j) * (v j - v j₀) =
        (∑ j, w j * v j) - (c * (∑ j, common j * v j) + (1 - c) * v j₀) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc c, ← Finset.mul_sum,
      ← Finset.sum_mul, wsum, common_sum]
    ring
  have bound' (w : J → ℝ) (wsum : ∑ j, w j = 1) (w_ge : ∀ j, c * common j ≤ w j) :
      0 ≤ ∑ j, (w j - c * common j) * (v j - v j₀) ∧
      (∑ j, (w j - c * common j) * (v j - v j₀)) ≤ (1 - c) * d := by
    refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (sub_nonneg.mpr (w_ge j)) (range j).1), ?_⟩
    calc
      _ ≤ ∑ j, (w j - c * common j) * d := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (range j).2 (sub_nonneg.mpr (w_ge j))
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, common_sum, wsum, mul_one]
  have bp := bound' p psum p_ge
  have bq := bound' q qsum q_ge
  rw [centered p psum] at bp
  rw [centered q qsum] at bq
  exact abs_le.mpr ⟨by linarith only [bp.1, bq.2], by linarith only [bp.2, bq.1]⟩

/-- Uniform contraction of log differences under a positive matrix. The
constant uses any positive lower and upper bounds on its entries. -/
theorem logSum_contracts [Nonempty J] (A : I → J → ℝ) {lo hi d : ℝ}
    (hlo : 0 < lo) (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    {x y : J → ℝ} (bound : OscillationBound (fun j => x j - y j) d) :
    OscillationBound (fun i => logSum A x i - logSum A y i) ((1 - lo / hi) * d) := by
  intro i k
  let z (s : ℝ) (j : J) := y j + s * (x j - y j)
  let F (s : ℝ) := logSum A (z s) i - logSum A (z s) k
  let prob (t : ℝ) (r : I) (j : J) :=
    A r j * Real.exp (z t j) / (∑ v, A r v * Real.exp (z t v))
  let common (t : ℝ) (j : J) := Real.exp (z t j) / (∑ v, Real.exp (z t v))
  have pos (r : I) (j : J) := hlo.trans_le (lower r j)
  have probSum (t : ℝ) (r : I) : ∑ j, prob t r j = 1 := by
    rw [← Finset.sum_div, div_self (logSum_den_pos A pos (z t) r).ne']
  have sumExp (t : ℝ) : 0 < ∑ j, Real.exp (z t j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have commonSum (t : ℝ) : ∑ j, common t j = 1 := by
    rw [← Finset.sum_div, div_self (sumExp t).ne']
  have minorize (t : ℝ) (r : I) (j : J) : lo / hi * common t j ≤ prob t r j := by
    have denLe : ∑ v, A r v * Real.exp (z t v) ≤ hi * ∑ v, Real.exp (z t v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (upper r v) (Real.exp_pos _).le
    dsimp only [common, prob]
    rw [div_mul_div_comm]
    exact (div_le_div_of_nonneg_left (mul_nonneg hlo.le (Real.exp_pos _).le)
      (logSum_den_pos A pos (z t) r) denLe).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (lower r j) (Real.exp_pos _).le)
        (logSum_den_pos A pos (z t) r).le)
  let deriv (t : ℝ) := (∑ j, prob t i j * (x j - y j)) - ∑ j, prob t k j * (x j - y j)
  have derivative (t : ℝ) : HasDerivAt F (deriv t) t :=
    (row_derivative A pos x y i t).sub (row_derivative A pos x y k t)
  have derivBound (t : ℝ) : ‖deriv t‖ ≤ (1 - lo / hi) * d := by
    rw [Real.norm_eq_abs]
    exact mean_diff_le (commonSum t) (probSum t i) (probSum t k) (minorize t i) (minorize t k) bound
  have endpoints : F 1 - F 0 = (logSum A x i - logSum A y i) - (logSum A x k - logSum A y k) := by
    have z0 : z 0 = y := by funext j; simp [z]
    have z1 : z 1 = x := by funext j; simp [z]
    simp only [F, z0, z1]
    ring
  rw [← endpoints, ← Real.norm_eq_abs]
  exact norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (derivative t).hasDerivWithinAt)
    (fun t _ => derivBound t)

variable [Fintype I] [Nonempty J]

/-- The update on world log multipliers before removing the common scale.
The functions `prior` and `utterance` are positive world weights and
cost-adjusted utterance weights, respectively. -/
noncomputable def rawUpdate (A : I → J → ℝ) (prior : I → ℝ) (utterance : J → ℝ)
    (x : I → ℝ) (i : I) : ℝ :=
  Real.log (prior i) - logSum A (fun j => Real.log (utterance j) - logSum (fun j i => A i j) x j) i

/-- One step on the likelihood scaling family, fixing the log multiplier
of the reference world at zero. -/
noncomputable def update (A : I → J → ℝ) (prior : I → ℝ) (utterance : J → ℝ)
    (reference : I) (x : I → ℝ) (i : I) : ℝ :=
  rawUpdate A prior utterance x i - rawUpdate A prior utterance x reference

omit [Nonempty J] in
private theorem update_reference (A : I → J → ℝ) (prior : I → ℝ) (utterance : J → ℝ)
    (reference : I) (x : I → ℝ) : update A prior utterance reference x reference = 0 := sub_self _

/-- The anchored scaling map contracts projective oscillation by the
product of the two normalization contraction factors. -/
theorem update_contracts (A : I → J → ℝ) (prior : I → ℝ) (utterance : J → ℝ)
    (reference : I) {lo hi d : ℝ}
    (hlo : 0 < lo) (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    {x y : I → ℝ} (bound : OscillationBound (fun i => x i - y i) d) :
    OscillationBound (fun i => update A prior utterance reference x i -
      update A prior utterance reference y i) ((1 - lo / hi) ^ 2 * d) := by
  let : Nonempty I := ⟨reference⟩
  have first := logSum_contracts (fun j i => A i j) hlo (fun j i => lower i j)
    (fun j i => upper i j) bound
  let col (x : I → ℝ) (j : J) := Real.log (utterance j) - logSum (fun j i => A i j) x j
  have colBound : OscillationBound (fun j => col x j - col y j) ((1 - lo / hi) * d) := by
    intro j k
    have eq : (col x j - col y j) - (col x k - col y k) =
        -((logSum (fun j i => A i j) x j - logSum (fun j i => A i j) y j) -
          (logSum (fun j i => A i j) x k - logSum (fun j i => A i j) y k)) := by
      dsimp only [col]
      ring
    rw [eq, abs_neg]
    exact first j k
  have second := logSum_contracts A hlo lower upper colBound
  intro i k
  have eq : (update A prior utterance reference x i - update A prior utterance reference y i) -
      (update A prior utterance reference x k - update A prior utterance reference y k) =
        -((logSum A (col x) i - logSum A (col y) i) - (logSum A (col x) k - logSum A (col y) k)) := by
    dsimp only [update, rawUpdate, col]
    ring
  rw [eq, abs_neg, pow_two, mul_assoc]
  exact second i k

/-- The scaling map has one fixed point and converges to it from every
finite log scaling vector. Positivity is required of the likelihood matrix. -/
theorem scaling_existsUnique_converges (A : I → J → ℝ) (prior : I → ℝ)
    (utterance : J → ℝ) (reference : I) (positive : ∀ i j, 0 < A i j) :
    ∃ x, Function.IsFixedPt (update A prior utterance reference) x ∧
      (∀ y, Function.IsFixedPt (update A prior utterance reference) y → y = x) ∧
      ∀ y, Tendsto (fun n => (update A prior utterance reference)^[n] y) atTop (𝓝 x) := by
  let : Nonempty I := ⟨reference⟩
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (I × J))
    (fun p => A p.1 p.2) Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (I × J))
    (fun p => A p.1 p.2) Finset.univ_nonempty
  let lo := A imin.1 imin.2
  let hi := A imax.1 imax.2
  have hlo : 0 < lo := positive _ _
  have hhi : 0 < hi := positive _ _
  have lower (i : I) (j : J) : lo ≤ A i j := hmin (i, j) (Finset.mem_univ _)
  have upper (i : I) (j : J) : A i j ≤ hi := hmax (i, j) (Finset.mem_univ _)
  have lohi : lo ≤ hi := upper imin.1 imin.2
  let factor := (1 - lo / hi) ^ 2
  have factorNonneg : 0 ≤ factor := sq_nonneg _
  have factorLt : factor < 1 := by
    have hn := sub_nonneg.mpr ((div_le_one hhi).mpr lohi)
    have ht : 1 - lo / hi < 1 := sub_lt_self _ (div_pos hlo hhi)
    exact (sq_lt_sq₀ hn zero_le_one).mpr ht |>.trans_eq (one_pow 2)
  let F := update A prior utterance reference
  have rate (n : ℕ) (x y : I → ℝ) :
      OscillationBound (fun i => F^[n] x i - F^[n] y i) (factor ^ n * (2 * dist x y)) := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      intro i j
      have atI := dist_le_pi_dist x y i
      have atJ := dist_le_pi_dist x y j
      rw [Real.dist_eq] at atI atJ
      exact (abs_sub _ _).trans (by linarith only [atI, atJ])
    | succ n ih =>
      simp only [Function.iterate_succ_apply', pow_succ, mul_comm (factor ^ n) factor, mul_assoc]
      exact update_contracts A prior utterance reference hlo lower upper ih
  have distRate (n : ℕ) (x y : I → ℝ) :
      dist (F^[n + 1] x) (F^[n + 1] y) ≤ factor ^ (n + 1) * (2 * dist x y) := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have h := rate (n + 1) x y i reference
    simp only [Function.iterate_succ_apply', F, update_reference, sub_self, sub_zero] at h
    rw [Real.dist_eq, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) factorLt
  have npos : 0 < n := by
    by_contra! hnz
    have eq : n = 0 := Nat.eq_zero_of_le_zero hnz
    norm_num [eq] at hn
  let k : NNReal := ⟨2 * factor ^ n, by positivity⟩
  have contract : ContractingWith k F^[n] := by
    refine ⟨?_, ?_⟩
    · change 2 * factor ^ n < 1
      linarith only [hn]
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero npos.ne'
      change _ ≤ (2 * factor ^ (m + 1)) * dist x y
      simpa only [mul_left_comm (2 : ℝ), mul_assoc] using distRate m x y
  let x := contract.fixedPoint F^[n]
  have fixed : Function.IsFixedPt F x := ContractingWith.isFixedPt_fixedPoint_iterate contract
  refine ⟨x, fixed, fun y heq => contract.fixedPoint_unique (heq.iterate n), fun y => ?_⟩
  have bound (m : ℕ) : dist (F^[m + 1] y) x ≤ factor ^ (m + 1) * (2 * dist y x) := by
    simpa only [(fixed.iterate (m + 1)).eq] using distRate m y x
  have limit : Tendsto (fun m : ℕ => factor ^ m * (2 * dist y x)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one factorNonneg factorLt).mul_const
      (2 * dist y x)
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨cutoff, hcutoff⟩ := Metric.tendsto_atTop.mp limit eps heps
  refine ⟨cutoff + 1, fun m hm => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have close := hcutoff (r + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at close
  exact (bound r).trans_lt close

end Hstar.Diffusion.PragmaticScaling
