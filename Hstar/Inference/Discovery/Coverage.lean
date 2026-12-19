module

public import Hstar.Inference.MissingMass
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Expected missing mass of a random cache
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace Hstar.Inference.Discovery

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : I → ℝ}

/-- Only the marginal probability of missing each state matters.
Membership may be arbitrarily dependent across states. -/
theorem expected_missing [Countable I] (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    (S : Ω → Finset I) (meas : ∀ i, MeasurableSet {ω | i ∉ S ω}) :
    (∫ ω, missing w (S ω) ∂μ) = ∑' i, w i * μ.real {ω | i ∉ S ω} := by
  classical
  let F (i : I) := Set.indicator {ω | i ∉ S ω} (fun _ => w i)
  have eq (ω : Ω) : missing w (S ω) = ∑' i, F i ω := by
    let v (i : I) := if i ∈ S ω then w i else 0
    have sv : Summable v := summable_of_ne_finset_zero (s := S ω) fun i hi => by simp [v, hi]
    have hv : ∑' i, v i = ∑ i ∈ S ω, w i := by
      rw [tsum_eq_sum (s := S ω) (fun i hi => by simp [v, hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [v, hi]
    rw [missing, ← hv, ← hw.tsum_sub sv]
    exact tsum_congr fun i => by by_cases h : i ∈ S ω <;> simp [v, F, h]
  have int (i : I) : Integrable (F i) μ := (integrable_const _).indicator (meas i)
  have val (i : I) : (∫ ω, F i ω ∂μ) = w i * μ.real {ω | i ∉ S ω} := by
    rw [integral_indicator_const _ (meas i), smul_eq_mul, mul_comm]
  have sum : Summable (fun i => ∫ ω, ‖F i ω‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_) hw
    have nn (ω : Ω) : 0 ≤ F i ω := Set.indicator_nonneg (fun _ _ => pw i) _
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (nn _), val]
    exact mul_le_of_le_one_right (pw i) measureReal_le_one
  simp_rw [eq]
  rw [← integral_tsum_of_summable_integral_norm int sum]
  exact tsum_congr val

/-- The cache of distinct points among the first n draws. -/
def seen [DecidableEq I] (X : ℕ → Ω → I) (n : ℕ) (ω : Ω) : Finset I :=
  (Finset.range n).image fun k => X k ω

/-- Independence of the miss events across time for each fixed state
suffices. The proposal can repeat points. -/
theorem iid_missing [Countable I] [DecidableEq I] (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    (X : ℕ → Ω → I) (q : I → ℝ)
    (meas : ∀ i k, MeasurableSet {ω | X k ω ≠ i})
    (ind : ∀ i, iIndepSet (fun k => {ω | X k ω ≠ i}) μ)
    (law : ∀ i k, μ.real {ω | X k ω ≠ i} = 1 - q i) (n : ℕ) :
    (∫ ω, missing w (seen X n ω) ∂μ) = ∑' i, w i * (1 - q i) ^ n := by
  have eq (i : I) : {ω | i ∉ seen X n ω} = ⋂ k ∈ Finset.range n, {ω | X k ω ≠ i} := by
    ext ω
    simp [seen]
  rw [expected_missing hw pw _ (fun i => by
    rw [eq]
    exact MeasurableSet.biInter (Finset.range n).countable_toSet fun k _ => meas i k)]
  refine tsum_congr fun i => congrArg (w i * ·) ?_
  rw [eq, measureReal_def, (iIndepSet_iff_meas_biInter (meas i)).mp (ind i),
    ENNReal.toReal_prod]
  simp_rw [← measureReal_def, law]
  simp


/-- Lower bounds on discovery probabilities conditional on still missing
a state, expressed without division by a possibly zero probability. -/
def Hazard (μ : Measure Ω) (S : ℕ → Ω → Finset I) (q : I → ℝ) : Prop :=
  ∀ n i, μ.real {ω | i ∉ S (n + 1) ω} ≤ (1 - q i) * μ.real {ω | i ∉ S n ω}

theorem Hazard.survival {S : ℕ → Ω → Finset I} {q : I → ℝ}
    (h : Hazard μ S q) (i : I) (hq : q i ≤ 1) (n : ℕ) :
    μ.real {ω | i ∉ S n ω} ≤ (1 - q i) ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ n ih =>
    rw [pow_succ']
    exact (h n i).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq))

theorem Hazard.bound [Countable I] {S : ℕ → Ω → Finset I} {q : I → ℝ}
    (h : Hazard μ S q) (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (meas : ∀ n i, MeasurableSet {ω | i ∉ S n ω}) (n : ℕ) :
    (∫ ω, missing w (S n ω) ∂μ) ≤ ∑' i, w i * (1 - q i) ^ n := by
  rw [expected_missing hw pw _ (meas n)]
  have hs : Summable (fun i => w i * μ.real {ω | i ∉ S n ω}) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (pw i) measureReal_nonneg)
      (fun i => mul_le_of_le_one_right (pw i) measureReal_le_one) hw
  refine hs.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (h.survival i (hq i).2 n) (pw i)) ?_
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (pw i)
    (pow_nonneg (sub_nonneg.mpr (hq i).2) _)) (fun i => mul_le_of_le_one_right (pw i)
      (pow_le_one₀ (sub_nonneg.mpr (hq i).2) (sub_le_self _ (hq i).1))) hw

end Hstar.Inference.Discovery
