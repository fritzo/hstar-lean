module

public import Hstar.Inference.Discovery.Coverage

/-!
# Coverage rates from exploration floors
-/

@[expose] public section

open MeasureTheory

namespace Hstar.Inference.Discovery

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w q : I → ℝ} {S : ℕ → Ω → Finset I}

private theorem miss_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (1 - x) ^ n * (1 + n * x) ≤ 1 := by
  have a := sub_nonneg.mpr hx.2
  calc
    _ ≤ (1 - x) ^ n * (1 + x) ^ n :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith [hx.1]) n) (pow_nonneg a n)
    _ = ((1 - x) * (1 + x)) ^ n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg a (by linarith [hx.1])) (by nlinarith [sq_nonneg x])

private theorem power_bound {x : ℝ} (hx : 0 ≤ x) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    x ^ b ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_one hx h hb.1).trans (le_add_of_nonneg_right hx)
  · exact (Real.rpow_le_rpow_of_exponent_le h hb.2).trans
      ((Real.rpow_one x).le.trans (le_add_of_nonneg_left zero_le_one))

/-- Effective budget is the product of the round count and exploration
floor. At exponent one, a finite support gives the cardinality bound. -/
theorem Hazard.power_rate [Countable I] (h : Hazard μ S q)
    (hw : Summable w) (pw : ∀ i, 0 ≤ w i) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (meas : ∀ n i, MeasurableSet {ω | i ∉ S n ω})
    {δ b : ℝ} (hd : 0 < δ) (floor : ∀ i, δ * w i ≤ q i)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (moment : Summable fun i => w i ^ (1 - b))
    {n : ℕ} (hn : 0 < n) :
    (∫ ω, missing w (S n ω) ∂μ) ≤ (∑' i, w i ^ (1 - b)) / (n * δ) ^ b := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := Real.rpow_pos_of_pos (mul_pos hn' hd) b
  rw [expected_missing hw pw _ (meas n), ← tsum_div_const]
  have hs : Summable (fun i => w i * μ.real {ω | i ∉ S n ω}) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (pw i) measureReal_nonneg)
      (fun i => mul_le_of_le_one_right (pw i) measureReal_le_one) hw
  refine hs.tsum_le_tsum (fun i => ?_) (moment.div_const _)
  rcases (pw i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul]
    exact div_nonneg (Real.rpow_nonneg (by rfl) _) hp.le
  have hpow := (power_bound (mul_nonneg (mul_pos hn' hd).le hi.le) hb).trans
    (show 1 + n * δ * w i ≤ 1 + n * q i by
      rw [mul_assoc]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (floor i) hn'.le))
  have hm := (mul_le_mul_of_nonneg_left hpow
    (pow_nonneg (sub_nonneg.mpr (hq i).2) n)).trans (miss_le (hq i) n)
  rw [Real.mul_rpow (mul_pos hn' hd).le hi.le] at hm
  refine (mul_le_mul_of_nonneg_left (h.survival i (hq i).2 n) hi.le).trans ?_
  rw [Real.rpow_sub hi, Real.rpow_one, le_div_iff₀ hp, le_div_iff₀ (Real.rpow_pos_of_pos hi _)]
  calc
    _ = w i * ((1 - q i) ^ n * ((n * δ) ^ b * w i ^ b)) := by ring
    _ ≤ w i := mul_le_of_le_one_right hi.le hm

/-- Protect a finite core of important points. Once the core is present
the tail bound holds at every later time, including adaptive stopping
times. No independence between points is needed. -/
theorem Hazard.anytime (h : Hazard μ S q) (pw : ∀ i, 0 ≤ w i)
    (grow : ∀ ω, Monotone fun n => S n ω)
    (core : Finset I) (hq : ∀ i ∈ core, q i ≤ 1) (n : ℕ) :
    μ.real {ω | ∃ m ≥ n, missing w core < missing w (S m ω)} ≤
      ∑ i ∈ core, (1 - q i) ^ n := by
  refine le_trans (measureReal_mono (s₂ := ⋃ i ∈ core, {ω | i ∉ S n ω}) ?_ (measure_ne_top _ _))
    ((measureReal_biUnion_finset_le core _).trans (Finset.sum_le_sum fun i hi =>
      h.survival i (hq i hi) n))
  rintro ω ⟨m, hnm, bad⟩
  by_contra miss
  have sub : core ⊆ S m ω := by
    intro i hi
    apply grow ω hnm
    exact by_contra fun hn => miss (Set.mem_iUnion₂.mpr ⟨i, hi, hn⟩)
  exact (not_le.mpr bad) (sub_le_sub_left
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pw i)) _)

/-- A global proposal mixed with arbitrary local exploration supplies
a floor whenever the global branch mass on each still unseen point
is guaranteed. No assumption on the local success rate is needed. -/
theorem hazard_of_refresh {δ : ℝ}
    (refresh : ∀ n i, δ * q i * μ.real {ω | i ∉ S n ω} ≤
      μ.real {ω | i ∉ S n ω ∧ i ∈ S (n + 1) ω})
    (grow : ∀ ω, Monotone fun n => S n ω)
    (meas : ∀ n i, MeasurableSet {ω | i ∉ S n ω}) :
    Hazard μ S (fun i => δ * q i) := by
  intro n i
  have sub : {ω | i ∉ S (n + 1) ω} ⊆ {ω | i ∉ S n ω} :=
    fun ω h hn => h (grow ω (Nat.le_succ n) hn)
  have eq : {ω | i ∉ S n ω ∧ i ∈ S (n + 1) ω} =
      {ω | i ∉ S n ω} \ {ω | i ∉ S (n + 1) ω} := by ext; simp
  have hh := refresh n i
  rw [eq, measureReal_sdiff sub (meas _ _)] at hh
  linarith

end Hstar.Inference.Discovery
