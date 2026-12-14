module

public import Hstar.Markov.OptimalRefresh

/-!
# Refresh regimes for varying portal probability

The controlling parameter is the portal probability times the square
of the half-circumference. All limits are along natural lengths.
-/

@[expose] public noncomputable section

open Filter Topology

namespace Hstar.Refresh

variable {a : ℕ → ℝ} {k : ℝ}

private theorem root_bound {b t v : ℝ} (hb : 0 ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hv : 0 ≤ v) : (odds b t - v) ^ 2 ≤ |balance b t v - 1| := by
  obtain ⟨hu, he⟩ := odds_spec hb ht
  rcases le_total v (odds b t) with h | h
  · have := balance_separation hb ht hv h
    rw [he] at this
    linarith [neg_le_abs (balance b t v - 1)]
  · have := balance_separation hb ht hu.1.le h
    rw [he] at this
    nlinarith [le_abs_self (balance b t v - 1)]

private theorem square_zero {f : ℕ → ℝ} {x : ℝ}
    (h : Tendsto (fun n : ℕ => (f n - x) ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h.sqrt

private theorem tendsto_slope {u : ℕ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => slope (1 / n) (u n)) atTop (𝓝 (slope 0 v)) := by
  unfold slope
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  exact tendsto_const_nhds.sub ((tendsto_const_nhds.mul (tendsto_const_nhds.sub ht)).div
    ((tendsto_const_nhds.add h).pow 2) (by exact pow_ne_zero _ (by linarith)))

/-- Portal probability must be positive only eventually. -/
theorem odds_limit (ha : ∀ᶠ n in atTop, 0 < a n) (hk : 0 ≤ k)
    (h : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop (𝓝 k)) :
    Tendsto (fun n : ℕ => odds (a n * (n : ℝ) ^ 2) (1 / n)) atTop (𝓝 (odds k 0)) := by
  let v := odds k 0
  obtain ⟨hv, he⟩ := odds_spec hk (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  have hs : Tendsto (fun n : ℕ => balance (a n * (n : ℝ) ^ 2) (1 / n) v)
      atTop (𝓝 (balance k 0 v)) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add
      (h.mul (tendsto_slope hv.1.le tendsto_const_nhds)))
  rw [show balance k 0 v = 1 from he] at hs
  have hz := (hs.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
  rw [sub_self, abs_zero] at hz
  apply square_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
  exact root_bound (by positivity) (reciprocal_mem (by exact_mod_cast hn')) hv.1.le

/-- Critical regime, including the boundary k = 0. -/
theorem critical (ha : ∀ᶠ n in atTop, 0 < a n) (hk : 0 ≤ k)
    (h : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop (𝓝 k)) :
    Tendsto (fun n : ℕ => optimal n (a n)) atTop (𝓝 (rate (odds k 0))) ∧
    Tendsto (fun n : ℕ => a n * cost n (a n) (optimal n (a n))) atTop
      (𝓝 (objective k 0 (odds k 0))) := by
  have ho := odds_limit ha hk h
  have hv := (odds_spec hk (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)).1.1
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine ⟨ho.div (tendsto_const_nhds.add ho) (by positivity), ?_⟩
  have hl : Tendsto (fun n : ℕ => objective (a n * (n : ℝ) ^ 2) (1 / n)
      (odds (a n * (n : ℝ) ^ 2) (1 / n))) atTop (𝓝 (objective k 0 (odds k 0))) := by
    unfold objective
    exact ((tendsto_const_nhds.add (tendsto_const_nhds.div ho hv.ne')).add ho).add
      (h.mul ((ht.mul (tendsto_const_nhds.add ho)).add ((tendsto_const_nhds.sub ht).mul
        ((ho.mul (tendsto_const_nhds.add ho)).div (tendsto_const_nhds.add ho) (by positivity)))))
  apply hl.congr'
  filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
  exact (rescale h1 hn (odds_spec (by positivity) (reciprocal_mem h1)).1.1).symm

theorem rare (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => optimal n (a n)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ => a n * cost n (a n) (optimal n (a n))) atTop (𝓝 4) := by
  obtain ⟨hu, he⟩ := odds_spec (le_refl (0 : ℝ))
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  simp only [balance, zero_mul, add_zero, mul_one] at he
  have e : odds 0 0 = 1 := by nlinarith [hu.1]
  have := critical ha le_rfl h
  rw [e] at this
  norm_num [rate, objective] at this ⊢
  exact this

private theorem rate_limit (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ => optimal n (a n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => n * Real.sqrt (a n) * optimal n (a n)) atTop (𝓝 (Real.sqrt 2)) := by
  let b (n : ℕ) := a n * (n : ℝ) ^ 2
  let u (n : ℕ) := odds (b n) (1 / n)
  have spec : ∀ᶠ n in atTop, 0 < b n ∧ 0 < u n ∧ balance (b n) (1 / n) (u n) = 1 := by
    filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
    have hb : 0 < b n := mul_pos hn (pow_pos (by linarith) _)
    have ho := odds_spec hb.le (reciprocal_mem hn1)
    exact ⟨hb, ho.1.1, ho.2⟩
  have hi : Tendsto (fun n => (b n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h
  have hz : Tendsto u atTop (𝓝 0) := by
    have hs : Tendsto (fun n => 2 * (b n)⁻¹) atTop (𝓝 0) := by
      simpa using hi.const_mul 2
    apply square_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [spec] with n hn
    obtain ⟨hb, hu, he⟩ := hn
    have hl := slope_lower (show (0 : ℝ) ≤ 1 / n by positivity) hu.le
    unfold balance at he
    rw [sub_zero, ← div_eq_mul_inv, le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ u n ^ 2 * b n by positivity)]
  have hw : Tendsto (fun n : ℕ => n * Real.sqrt (a n) * u n) atTop (𝓝 (Real.sqrt 2)) := by
    have hs := hi.add (tendsto_slope le_rfl hz)
    have hl := (hs.inv₀ (by norm_num [slope])).sqrt
    rw [show (0 + slope 0 0)⁻¹ = 2 by norm_num [slope]] at hl
    apply hl.congr'
    filter_upwards [spec, ha] with n hn hn'
    obtain ⟨hb, hu, he⟩ := hn
    have e : ((b n)⁻¹ + slope (1 / n) (u n))⁻¹ = b n * u n ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      unfold balance at he
      calc
        _ = u n ^ 2 * (1 + b n * slope (1 / n) (u n)) := by field_simp
        _ = _ := he
    rw [e, show b n * u n ^ 2 = (n * Real.sqrt (a n) * u n) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le]; unfold b; ring, Real.sqrt_sq (by positivity)]
  have hd : Tendsto (fun n => 1 + u n) atTop (𝓝 1) := by simpa using hz.const_add 1
  constructor
  · simpa only [Pi.div_def, optimal, rate, u, b, zero_div] using hz.div hd one_ne_zero
  · simpa only [Pi.div_def, optimal, rate, u, b, div_one, mul_div_assoc] using hw.div hd one_ne_zero

/-- The exact normalized excess cost in terms of the scaled rate s. -/
private theorem excess {n p r : ℝ} (hn : 0 < n) (hp : 0 < p) (hr : 0 < r) (hu : r < 1) :
    let s := n * Real.sqrt p * r
    Real.sqrt p * (cost n p r / n - 1) =
      1 / (s * (1 - r)) + (1 / n) * s / (1 - r) +
        (1 - 1 / n) * s / ((1 - r) * (2 - r)) := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 2 - r := by linarith
  have hs := Real.sqrt_pos.mpr hp
  dsimp only [cost, corridor, trap]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le]
  ring

/-- When the scaled portal mass diverges, the scaled optimal rate and
the scaled excess time per unit distance both converge to the square root of two. -/
theorem frequent (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ => optimal n (a n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => n * Real.sqrt (a n) * optimal n (a n)) atTop (𝓝 (Real.sqrt 2)) ∧
    Tendsto (fun n : ℕ => Real.sqrt (a n) * (cost n (a n) (optimal n (a n)) / n - 1))
      atTop (𝓝 (Real.sqrt 2)) := by
  obtain ⟨hr, hs⟩ := rate_limit ha h
  refine ⟨hr, hs, ?_⟩
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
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
  apply hl.congr'
  filter_upwards [ha, eventually_ge_atTop 1] with n hn hn'
  have h1n : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
  have hm := optimal_mem h1n hn
  exact (excess (by linarith : (0 : ℝ) < n) hn hm.1 (by linarith [hm.2])).symm

/-- For fixed portal probability p the optimal time is asymptotically linear. -/
theorem ballistic {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => n * optimal n p) atTop (𝓝 (Real.sqrt (2 / p))) ∧
    Tendsto (fun n : ℕ => cost n p (optimal n p) / n) atTop
      (𝓝 (1 + Real.sqrt (2 / p))) := by
  have ht : Tendsto (fun n : ℕ => p * (n : ℝ) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hp
  obtain ⟨_, hr, hc⟩ := frequent (a := fun _ => p) (Eventually.of_forall fun _ => hp) ht
  have hs := (Real.sqrt_pos.mpr hp).ne'
  rw [Real.sqrt_div (by norm_num)]
  constructor
  · apply (hr.div_const (Real.sqrt p)).congr'
    exact Eventually.of_forall fun n => by dsimp; field_simp
  · apply ((hc.div_const (Real.sqrt p)).const_add 1).congr'
    exact Eventually.of_forall fun n => by dsimp; field_simp; ring

/-- Strictly decreasing crossover curve as scaled portal mass grows. -/
theorem critical_decreasing {b : ℝ} (hk : 0 ≤ k) (hb : k < b) :
    rate (odds b 0) < rate (odds k 0) := by
  have ht : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨hu, _⟩, he⟩ := odds_spec hk ht
  obtain ⟨⟨hv, _⟩, hf⟩ := odds_spec (hk.trans hb.le) ht
  have hs : 0 < slope 0 (odds k 0) := by linarith [slope_lower ht.1 hu.le]
  have hlt : odds b 0 < odds k 0 := by
    by_contra! hn
    have h := balance_separation (hk.trans hb.le) ht hu.le hn
    have h' : balance k 0 (odds k 0) < balance b 0 (odds k 0) :=
      mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_right hb hs) _) (by positivity)
    linarith [sq_nonneg (odds b 0 - odds k 0)]
  unfold rate
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem critical_interior (hk : 0 < k) : rate (odds k 0) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have ht : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨hu, _⟩, _⟩ := odds_spec hk.le ht
  have hv := (odds_spec (le_refl 0) ht).1.2
  have hp := (odds_spec (le_refl 0) ht).1.1
  refine ⟨div_pos hu (by positivity), (critical_decreasing le_rfl hk).trans_le ?_⟩
  unfold rate
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- At a positive critical parameter the optimal time grows quadratically. -/
theorem critical_cost (ha : ∀ᶠ n in atTop, 0 < a n) (hk : 0 < k)
    (h : Tendsto (fun n : ℕ => a n * (n : ℝ) ^ 2) atTop (𝓝 k)) :
    Tendsto (fun n : ℕ => cost n (a n) (optimal n (a n)) / (n : ℝ) ^ 2) atTop
      (𝓝 (objective k 0 (odds k 0) / k)) := by
  apply (((critical ha hk.le h).2).div h hk.ne').congr'
  filter_upwards [ha] with n hn
  exact mul_div_mul_left _ _ hn.ne'

/-- Every fixed interior rate gives a positive quadratic leading coefficient. -/
theorem diffusive {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (hu : r < 1) :
    Tendsto (fun n : ℕ => cost n p r / (n : ℝ) ^ 2) atTop
      (𝓝 (r / ((1 - r) * (2 - r)))) ∧ 0 < r / ((1 - r) * (2 - r)) := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 2 - r := by linarith
  refine ⟨?_, by positivity⟩
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hl := (((ht.pow 2).const_mul (trap p r)).add (ht.div_const (1 - r))).add
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const r).div_const ((1 - r) * (2 - r)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    add_zero, sub_zero, one_mul, zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [cost, corridor, trap]
  field_simp
  ring

end Hstar.Refresh
