module

public import Hstar.Markov.OptimalRefresh

/-!
# Observable regime identification and adaptive refresh

Without knowing the portal mass `a` or corridor length `n` in advance, run a
probe at the canonical rate `1 / 2` and observe the ratio of corridor traversal
time to trap escape time:

  `probeRatio n a = corridor n (1 / 2) / trap a (1 / 2)`.

We prove:
1. `probeRatio n a` sandwiches the controlling parameter `k = a * n ^ 2`
   between `k / 6` and `k / 2` for all `n ≥ 1` and `a > 0`, and identifies all
   three refresh regimes (`k → 0`, `k → c`, `k → ∞`) purely from observables.
2. The closed-form adaptive rate `adaptiveRate R = rate (1 / √(1 + 3 * R))`
   is uniformly **2-competitive** with the omniscient optimal rate `optimal n a`
   across all `n ≥ 1` and `a > 0`:
     `cost n a (adaptiveRate (probeRatio n a)) ≤ 2 * cost n a (optimal n a)`.
3. In both the rare-portal regime (`k → 0`) and the frequent-portal regime
   (`k → ∞`), `adaptiveRate (probeRatio n (a n))` achieves the exact same
   asymptotic rate and cost constants (`1 / 2`, `4`, and `√2`) as `optimal`.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Hstar.Refresh

/-- Observable ratio of corridor traversal time to trap escape time at the
canonical probe rate `1 / 2`. -/
def probeRatio (n a : ℝ) : ℝ :=
  corridor n (1 / 2) / trap a (1 / 2)

/-- Closed-form odds estimated from the observable probe ratio alone. -/
def adaptiveOdds (R : ℝ) : ℝ :=
  1 / Real.sqrt (1 + 3 * R)

/-- Closed-form refresh rate estimated from the observable probe ratio alone. -/
def adaptiveRate (R : ℝ) : ℝ :=
  rate (adaptiveOdds R)

theorem probeRatio_eq {n a : ℝ} (ha : 0 < a) :
    probeRatio n a = a * n ^ 2 / 6 + a * n / 3 := by
  unfold probeRatio corridor trap
  field_simp [ha.ne']
  ring

theorem probeRatio_factor {n a : ℝ} (hn : 0 < n) (ha : 0 < a) :
    probeRatio n a = a * n ^ 2 * (1 / 6 + 1 / (3 * n)) := by
  rw [probeRatio_eq ha]
  field_simp [hn.ne']

theorem probeRatio_bounds {n a : ℝ} (hn : 1 ≤ n) (ha : 0 < a) :
    a * n ^ 2 / 6 ≤ probeRatio n a ∧ probeRatio n a ≤ a * n ^ 2 / 2 := by
  rw [probeRatio_eq ha]
  have h1 : a * n ≤ a * n ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) ha.le
  exact ⟨by linarith [mul_pos ha (show 0 < n by linarith)], by linarith⟩

theorem adaptiveOdds_pos {R : ℝ} (hR : 0 ≤ R) : 0 < adaptiveOdds R := by
  unfold adaptiveOdds
  positivity

theorem adaptiveOdds_le_one {R : ℝ} (hR : 0 ≤ R) : adaptiveOdds R ≤ 1 := by
  unfold adaptiveOdds
  rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + 3 * R) := Real.sqrt_le_sqrt (by linarith)

theorem adaptiveRate_mem {R : ℝ} (hR : 0 < R) :
    adaptiveRate R ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hu : 0 < adaptiveOdds R := adaptiveOdds_pos hR.le
  have hlt : adaptiveOdds R < 1 := by
    unfold adaptiveOdds
    rw [div_lt_one (Real.sqrt_pos.mpr (by linarith))]
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 3 * R) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  change adaptiveOdds R / (1 + adaptiveOdds R) ∈ Set.Ioo (0 : ℝ) (1 / 2)
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

/-! ### Observable regime identification -/

theorem probeRatio_tendsto_zero_iff {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) :
    Tendsto (fun n : ℕ => probeRatio n (a n)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop (𝓝 0) := by
  constructor
  · intro h
    have h6 : Tendsto (fun n : ℕ => 6 * probeRatio n (a n)) atTop (𝓝 0) := by
      simpa using h.const_mul 6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6 ?_ ?_
    · filter_upwards [ha] with n hn; positivity
    · filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
      have hb := (probeRatio_bounds hn1 hn).1
      linarith
  · intro h
    have h2 : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using h.div_const 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
      have hb := (probeRatio_bounds hn1 hn).1
      have hnn : 0 ≤ a n * (n : ℝ) ^ 2 / 6 := by positivity
      linarith
    · filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
      exact (probeRatio_bounds hn1 hn).2

theorem probeRatio_tendsto_const_iff {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) {c : ℝ} :
    Tendsto (fun n : ℕ => probeRatio n (a n)) atTop (𝓝 c) ↔
      Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop (𝓝 (6 * c)) := by
  have hfac : Tendsto (fun n : ℕ => (1 : ℝ) / 6 + 1 / (3 * (n : ℝ))) atTop (𝓝 (1 / 6)) := by
    have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h3 : Tendsto (fun n : ℕ => 1 / (3 * (n : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ht.div_const 3
    simpa using tendsto_const_nhds.add h3
  constructor
  · intro h
    have hd : Tendsto (fun n : ℕ => probeRatio n (a n) / (1 / 6 + 1 / (3 * (n : ℝ))))
        atTop (𝓝 (c / (1 / 6))) := h.div hfac (by norm_num)
    rw [show c / (1 / 6) = 6 * c by ring] at hd
    refine hd.congr' ?_
    filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn'
    rw [probeRatio_factor hn1 hn]
    have hpos : (1 : ℝ) / 6 + 1 / (3 * (n : ℝ)) ≠ 0 := by positivity
    exact mul_div_cancel_right₀ _ hpos
  · intro h
    have hm : Tendsto (fun n : ℕ => (a n * (n : ℝ) ^ 2) * (1 / 6 + 1 / (3 * (n : ℝ))))
        atTop (𝓝 ((6 * c) * (1 / 6))) := h.mul hfac
    rw [show (6 * c) * (1 / 6) = c by ring] at hm
    refine hm.congr' ?_
    filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
    exact (probeRatio_factor (by exact_mod_cast hn') hn).symm

theorem probeRatio_tendsto_atTop_iff {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) :
    Tendsto (fun n : ℕ => probeRatio n (a n)) atTop atTop ↔
      Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop_mono' atTop ?_ (h.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
    filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    have hb := (probeRatio_bounds hn1 hn).2
    linarith
  · intro h
    refine tendsto_atTop_mono' atTop ?_ (h.atTop_div_const (show (0 : ℝ) < 6 by norm_num))
    filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
    exact (probeRatio_bounds (by exact_mod_cast hn') hn).1

/-! ### Universal 2-competitiveness of `adaptiveRate` -/

private theorem corridor_term_scale {u lam : ℝ} (hu : 0 < u) (hlam : 1 ≤ lam) :
    (lam * u) * (1 + lam * u) / (2 + lam * u) ≤ lam ^ 2 * (u * (1 + u) / (2 + u)) := by
  have h1 : 0 < 2 + u := by linarith
  have h2 : 0 < 2 + lam * u := by nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ h2 h1]
  have hdiff :
      lam ^ 2 * (u * (1 + u)) * (2 + lam * u) - lam * u * (1 + lam * u) * (2 + u) =
      lam * u * (2 * (lam - 1) + (lam ^ 2 - 1) * u + lam * (lam - 1) * u ^ 2) := by ring
  have hnn : 0 ≤ lam * u * (2 * (lam - 1) + (lam ^ 2 - 1) * u + lam * (lam - 1) * u ^ 2) := by
    have hlam0 : 0 ≤ lam := by linarith
    have hlam1 : 0 ≤ lam - 1 := by linarith
    have hlam2 : 0 ≤ lam ^ 2 - 1 := by nlinarith
    positivity
  linarith

private theorem corridor_term_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u * (1 + u) / (2 + u) ≤ v * (1 + v) / (2 + v) := by
  have h1 : 0 < 2 + u := by linarith
  have h2 : 0 < 2 + v := by linarith
  rw [div_le_div_iff₀ h1 h2]
  have hdiff : v * (1 + v) * (2 + u) - u * (1 + u) * (2 + v) =
      (v - u) * (2 + 2 * (u + v) + u * v) := by ring
  have hnn : 0 ≤ (v - u) * (2 + 2 * (u + v) + u * v) := by
    have : 0 ≤ v - u := by linarith
    have : 0 ≤ v := by linarith
    positivity
  linarith

/-- Universal 2-competitiveness: the observable adaptive rate achieves at most
twice the omniscient optimal hitting time across all `n ≥ 1` and `a > 0`. -/
theorem adaptiveRate_two_competitive {n a : ℝ} (hn : 1 ≤ n) (ha : 0 < a) :
    cost n a (adaptiveRate (probeRatio n a)) ≤ 2 * cost n a (optimal n a) := by
  let k := a * n ^ 2
  let t := 1 / n
  let R := probeRatio n a
  let u := odds k t
  let v := adaptiveOdds R
  have hk : 0 < k := by positivity
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := reciprocal_mem hn
  have hR : probeRatio n a ∈ Set.Icc (k / 6) (k / 2) := probeRatio_bounds hn ha
  have hRpos : 0 < R := by linarith [hR.1]
  obtain ⟨⟨hu_pos, hu_le⟩, hbal⟩ := odds_spec hk.le ht
  have hv_pos : 0 < v := adaptiveOdds_pos hRpos.le
  -- Bound the ratio between u and v via their reciprocal squares
  have hsl_lo : 1 / 2 ≤ slope t u := slope_lower ht.1 hu_pos.le
  have hsl_hi : slope t u ≤ 1 := by
    unfold slope
    have h1 : 0 ≤ 2 * (1 - t) / (2 + u) ^ 2 := div_nonneg (by linarith [ht.2]) (by positivity)
    linarith
  have hu_sq_lo : 1 + k / 2 ≤ 1 / u ^ 2 := by
    rw [le_div_iff₀ (pow_pos hu_pos 2)]
    have hbal' : u ^ 2 * (1 + k * slope t u) = 1 := hbal
    have h1 : 1 + k / 2 ≤ 1 + k * slope t u := by nlinarith
    have h2 : u ^ 2 * (1 + k / 2) ≤ u ^ 2 * (1 + k * slope t u) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
    linarith
  have hu_sq_hi : 1 / u ^ 2 ≤ 1 + k := by
    rw [div_le_iff₀ (pow_pos hu_pos 2)]
    have hbal' : u ^ 2 * (1 + k * slope t u) = 1 := hbal
    have h1 : 1 + k * slope t u ≤ 1 + k := by nlinarith
    have h2 : u ^ 2 * (1 + k * slope t u) ≤ u ^ 2 * (1 + k) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
    linarith
  have hv_sq : 1 / v ^ 2 = 1 + 3 * R := by
    unfold v adaptiveOdds
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith), one_div_one_div]
  -- v ≤ √2 * u
  have hv_le : v ≤ Real.sqrt 2 * u := by
    have hsq : v ^ 2 ≤ 2 * u ^ 2 := by
      have h1 : 1 + k ≤ 2 * (1 + 3 * R) := by linarith [hR.1]
      have h2 : 1 / u ^ 2 ≤ 2 * (1 / v ^ 2) := by linarith [hu_sq_hi, hv_sq]
      have hu2 : 0 < u ^ 2 := pow_pos hu_pos 2
      have hv2 : 0 < v ^ 2 := pow_pos hv_pos 2
      rw [div_le_iff₀ hu2] at h2
      have h3 : v ^ 2 * 1 ≤ v ^ 2 * (2 * (1 / v ^ 2) * u ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hv2.le
      have h4 : v ^ 2 * (2 * (1 / v ^ 2) * u ^ 2) = 2 * u ^ 2 := by field_simp [hv2.ne']
      linarith
    have hsq' : v ^ 2 ≤ (Real.sqrt 2 * u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact hsq
    nlinarith [Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) hu_pos.le]
  -- u ≤ 2 * v (in fact u ≤ √3 * v)
  have hu_le_2v : u ≤ 2 * v := by
    have hsq : u ^ 2 ≤ 4 * v ^ 2 := by
      have h1 : 1 + 3 * R ≤ 4 * (1 + k / 2) := by linarith [hR.2]
      have h2 : 1 / v ^ 2 ≤ 4 * (1 / u ^ 2) := by linarith [hu_sq_lo, hv_sq]
      have hu2 : 0 < u ^ 2 := pow_pos hu_pos 2
      have hv2 : 0 < v ^ 2 := pow_pos hv_pos 2
      rw [div_le_iff₀ hv2] at h2
      have h3 : u ^ 2 * 1 ≤ u ^ 2 * (4 * (1 / u ^ 2) * v ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hu2.le
      have h4 : u ^ 2 * (4 * (1 / u ^ 2) * v ^ 2) = 4 * v ^ 2 := by
        rw [show u ^ 2 * (4 * (1 / u ^ 2) * v ^ 2) = 4 * (u ^ 2 * (1 / u ^ 2)) * v ^ 2 by ring,
          mul_one_div_cancel hu2.ne', mul_one]
      linarith
    nlinarith
  -- Compare objectives
  apply le_of_mul_le_mul_left _ ha
  rw [adaptiveRate, optimal, ← mul_assoc, mul_comm a 2, mul_assoc,
    rescale hn ha hv_pos, rescale hn ha hu_pos]
  change objective k t v ≤ 2 * objective k t u
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsqrt2_ge : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hinv : 1 / v ≤ 2 * (1 / u) := by
    rw [mul_one_div, div_le_div_iff₀ hv_pos hu_pos]
    linarith
  have hv_le_2u : v ≤ 2 * u := by nlinarith
  have hcor : v * (1 + v) / (2 + v) ≤ 2 * (u * (1 + u) / (2 + u)) := by
    calc
      v * (1 + v) / (2 + v) ≤ (Real.sqrt 2 * u) * (1 + Real.sqrt 2 * u) / (2 + Real.sqrt 2 * u) :=
        corridor_term_mono hv_pos.le hv_le
      _ ≤ (Real.sqrt 2) ^ 2 * (u * (1 + u) / (2 + u)) := corridor_term_scale hu_pos hsqrt2_ge
      _ = 2 * (u * (1 + u) / (2 + u)) := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ht1 : 0 ≤ t := ht.1
  have ht2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hterm1 : t * (1 + v) ≤ 2 * (t * (1 + u)) := by nlinarith
  have hterm2 : (1 - t) * (v * (1 + v) / (2 + v)) ≤ 2 * ((1 - t) * (u * (1 + u) / (2 + u))) := by
    nlinarith
  unfold objective
  nlinarith

/-! ### Exact asymptotic optimality in both extreme regimes -/

/-- In the rare-portal regime `a n * n ^ 2 → 0`, `adaptiveRate` matches the
exact optimal rate `1 / 2` and optimal cost floor `4 / a n`. -/
theorem adaptiveRate_rare {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => adaptiveRate (probeRatio n (a n))) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n : ℕ => a n * cost n (a n) (adaptiveRate (probeRatio n (a n)))) atTop (𝓝 4) := by
  have hR : Tendsto (fun n : ℕ => probeRatio n (a n)) atTop (𝓝 0) :=
    (probeRatio_tendsto_zero_iff ha).mpr h
  have hu : Tendsto (fun n : ℕ => adaptiveOdds (probeRatio n (a n))) atTop (𝓝 1) := by
    unfold adaptiveOdds
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (1 + 3 * probeRatio n (a n))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 + 3 * probeRatio n (a n)) atTop (𝓝 (1 + 3 * 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add (hR.const_mul 3)
      simpa [Real.sqrt_one] using h0.sqrt
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div h1 one_ne_zero
  have hr : Tendsto (fun n : ℕ => adaptiveRate (probeRatio n (a n))) atTop (𝓝 (1 / 2)) := by
    unfold adaptiveRate rate
    have hden : Tendsto (fun n : ℕ => 1 + adaptiveOdds (probeRatio n (a n))) atTop (𝓝 (1 + 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add hu
    simpa [Pi.div_def, one_add_one_eq_two] using hu.div hden (by norm_num)
  refine ⟨hr, ?_⟩
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hobj : Tendsto (fun n : ℕ => objective (a n * (n : ℝ) ^ 2) (1 / (n : ℝ))
      (adaptiveOdds (probeRatio n (a n)))) atTop (𝓝 4) := by
    unfold objective
    have hmain := ((tendsto_const_nhds (x := (2 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div hu one_ne_zero)).add hu
    have hcor := h.mul ((ht.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hu)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul
        ((hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hu)).div
          ((tendsto_const_nhds (x := (2 : ℝ))).add hu) (by norm_num))))
    have htot := hmain.add hcor
    norm_num at htot ⊢
    exact htot
  refine hobj.congr' ?_
  filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have hRpos : 0 ≤ probeRatio n (a n) := by
    have := (probeRatio_bounds hn1 hn).1
    have : 0 ≤ a n * (n : ℝ) ^ 2 / 6 := by positivity
    linarith
  exact (rescale hn1 hn (adaptiveOdds_pos hRpos)).symm

/-- In the frequent-portal regime `a n * n ^ 2 → ∞`, `adaptiveRate` matches
the exact optimal ballistic scaling `n * √(a n) * r → √2` and exact excess
traversal cost `√(a n) * (cost / n - 1) → √2`. -/
theorem adaptiveRate_frequent {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ => adaptiveRate (probeRatio n (a n))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => n * Real.sqrt (a n) * adaptiveRate (probeRatio n (a n)))
        atTop (𝓝 (Real.sqrt 2)) ∧
      Tendsto (fun n : ℕ => Real.sqrt (a n) *
        (cost n (a n) (adaptiveRate (probeRatio n (a n))) / n - 1))
        atTop (𝓝 (Real.sqrt 2)) := by
  have hR : Tendsto (fun n : ℕ => probeRatio n (a n)) atTop atTop :=
    (probeRatio_tendsto_atTop_iff ha).mpr h
  have hden : Tendsto (fun n : ℕ => Real.sqrt (1 + 3 * probeRatio n (a n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ)
        (hR.const_mul_atTop (show (0 : ℝ) < 3 by norm_num)))
  have hu : Tendsto (fun n : ℕ => adaptiveOdds (probeRatio n (a n))) atTop (𝓝 0) := by
    simpa only [adaptiveOdds, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  have hd : Tendsto (fun n : ℕ => 1 + adaptiveOdds (probeRatio n (a n))) atTop (𝓝 1) := by
    simpa using hu.const_add 1
  have hr : Tendsto (fun n : ℕ => adaptiveRate (probeRatio n (a n))) atTop (𝓝 0) := by
    simpa only [Pi.div_def, adaptiveRate, rate, zero_div] using hu.div hd one_ne_zero
  have hi : Tendsto (fun n : ℕ => (a n * (n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hscale_u : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (a n) * adaptiveOdds (probeRatio n (a n)))
      atTop (𝓝 (Real.sqrt 2)) := by
    have hinner : Tendsto (fun n : ℕ => (a n * (n : ℝ) ^ 2)⁻¹ + (1 / 2 + 1 / (n : ℝ)))
        atTop (𝓝 (1 / 2)) := by
      have h1 := hi.add ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add ht)
      simpa using h1
    have hlim : Tendsto (fun n : ℕ => 1 / Real.sqrt ((a n * (n : ℝ) ^ 2)⁻¹ + (1 / 2 + 1 / (n : ℝ))))
        atTop (𝓝 (Real.sqrt 2)) := by
      have hs := hinner.sqrt
      have hdiv := tendsto_const_nhds (x := (1 : ℝ)).div hs (by positivity)
      rw [show (1 : ℝ) / Real.sqrt (1 / 2) = Real.sqrt 2 by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]] at hdiv
      exact hdiv
    refine hlim.congr' ?_
    filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn'
    have hk : 0 < a n * (n : ℝ) ^ 2 := by positivity
    unfold adaptiveOdds
    rw [probeRatio_factor hn1 hn]
    have hsq_num : (n : ℝ) * Real.sqrt (a n) = Real.sqrt (a n * (n : ℝ) ^ 2) := by
      rw [Real.sqrt_mul hn.le, Real.sqrt_sq hn1.le, mul_comm]
    rw [hsq_num, mul_one_div, ← Real.sqrt_div hk.le]
    have heq : (a n * (n : ℝ) ^ 2) / (1 + 3 * (a n * (n : ℝ) ^ 2 * (1 / 6 + 1 / (3 * (n : ℝ))))) =
        1 / ((a n * (n : ℝ) ^ 2)⁻¹ + (1 / 2 + 1 / (n : ℝ))) := by
      field_simp [hk.ne', hn1.ne']
      ring
    rw [heq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hs : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (a n) * adaptiveRate (probeRatio n (a n)))
      atTop (𝓝 (Real.sqrt 2)) := by
    have hdiv := hscale_u.div hd one_ne_zero
    simpa only [Pi.div_def, adaptiveRate, rate, div_one, mul_div_assoc] using hdiv
  refine ⟨hr, hs, ?_⟩
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
  have h2 := (tendsto_const_nhds (x := (2 : ℝ))).sub hr
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have hl := (((tendsto_const_nhds (x := (1 : ℝ))).div (hs.mul h1) (by norm_num)).add
    ((ht.mul hs).div h1 (by norm_num))).add ((h3.mul hs).div (h1.mul h2) (by norm_num))
  have eq : 1 / (Real.sqrt 2 * (1 - 0)) + 0 * Real.sqrt 2 / (1 - 0) +
      (1 - 0) * Real.sqrt 2 / ((1 - 0) * (2 - 0)) = Real.sqrt 2 := by
    norm_num
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [eq] at hl
  refine hl.congr' ?_
  filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have hRpos : 0 < probeRatio n (a n) := by
    have := (probeRatio_bounds hn1 hn).1
    have : 0 < a n * (n : ℝ) ^ 2 / 6 := by positivity
    linarith
  have hm := adaptiveRate_mem hRpos
  have h1r : 0 < 1 - adaptiveRate (probeRatio n (a n)) := by linarith [hm.2]
  have h2r : 0 < 2 - adaptiveRate (probeRatio n (a n)) := by linarith [hm.2]
  have hsq : 0 < Real.sqrt (a n) := Real.sqrt_pos.mpr hn
  have hnpos : (0 : ℝ) < n := by linarith
  simp only [Pi.div_def, cost, corridor, trap]
  field_simp [hnpos.ne', hn.ne', hm.1.ne', h1r.ne', h2r.ne', hsq.ne']
  ring_nf
  simp only [Real.sq_sqrt hn.le]
  ring

end Hstar.Refresh
