module

public import Hstar.Markov.RefreshTrap

/-!
# Optimal refresh between a neutral trap and a cycle

Write u for the odds of refresh, k for portal probability times squared
corridor length, and t for reciprocal length. The normalized optimality
equation is well-conditioned even at t = 0 or k = 0.
-/

@[expose] public noncomputable section

namespace Hstar.Refresh

/-- Convert odds to probability. -/
def rate (u : ℝ) := u / (1 + u)

/-- The corridor contribution to the derivative in odds coordinates. -/
def slope (t u : ℝ) := 1 - 2 * (1 - t) / (2 + u) ^ 2

/-- The optimal odds solve balance k t u = 1. -/
def balance (k t u : ℝ) := u ^ 2 * (1 + k * slope t u)

variable {k t u v : ℝ}

theorem slope_lower (ht : 0 ≤ t) (hu : 0 ≤ u) : 1 / 2 ≤ slope t u := by
  unfold slope
  have h : 0 < (2 + u) ^ 2 := by positivity
  rw [le_sub_comm, div_le_iff₀ h]
  nlinarith

private theorem slope_mono (ht : t ≤ 1) (hu : 0 ≤ u) (hv : u ≤ v) :
    slope t u ≤ slope t v := by
  unfold slope
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by linarith) (by positivity)
    (by nlinarith)) _

theorem balance_separation (hk : 0 ≤ k) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    (v - u) ^ 2 ≤ balance k t v - balance k t u := by
  have hs := slope_mono ht.2 hu hv
  have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ v ^ 2 * k by positivity)
  have hp := mul_nonneg (show 0 ≤ v ^ 2 - u ^ 2 by nlinarith)
    (mul_nonneg hk (show 0 ≤ slope t u by linarith [slope_lower ht.1 hu]))
  unfold balance
  nlinarith

theorem exists_odds (hk : 0 ≤ k) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ u ∈ Set.Ioc (0 : ℝ) 1, balance k t u = 1 := by
  have hc : ContinuousOn (balance k t) (Set.Icc 0 1) := by
    unfold balance slope
    fun_prop (disch := intro x hx; have := hx.1; positivity)
  have hl : balance k t 0 = 0 := by simp [balance]
  have hr : 1 ≤ balance k t 1 := by
    have hs : 0 ≤ slope t 1 := by linarith [slope_lower ht.1 (show (0 : ℝ) ≤ 1 by norm_num)]
    simpa [balance] using mul_nonneg hk hs
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hc
    (show (1 : ℝ) ∈ Set.Icc (balance k t 0) (balance k t 1) from ⟨by linarith, hr⟩)
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, hx.2⟩, he⟩
  rintro rfl
  linarith

/-- Selected root, extended by zero outside the parameter domain. -/
def odds (k t : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ k ∧ t ∈ Set.Icc (0 : ℝ) 1 then (exists_odds h.1 h.2).choose else 0

theorem odds_spec (hk : 0 ≤ k) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    odds k t ∈ Set.Ioc (0 : ℝ) 1 ∧ balance k t (odds k t) = 1 := by
  unfold odds
  rw [dite_eq_left (And.intro hk ht)]
  exact (exists_odds hk ht).choose_spec


/-- The minimizer in probability coordinates. -/
def optimal (n a : ℝ) := rate (odds (a * n ^ 2) (1 / n))

/-- Total cost multiplied by the portal probability, in odds coordinates. -/
def objective (k t u : ℝ) :=
  2 + 1 / u + u + k * (t * (1 + u) + (1 - t) * (u * (1 + u) / (2 + u)))

variable {n a : ℝ}

theorem rescale (hn : 1 ≤ n) (ha : 0 < a) (hu : 0 < u) :
    a * cost n a (rate u) = objective (a * n ^ 2) (1 / n) u := by
  have hn' : 0 < n := by linarith
  have e1 : 1 - rate u = 1 / (1 + u) := by unfold rate; field_simp; ring
  have e2 : 2 - rate u = (2 + u) / (1 + u) := by unfold rate; field_simp; ring
  unfold cost trap corridor objective
  rw [e1, e2]
  unfold rate
  field_simp
  ring

private theorem gap (hu : 0 < u) (hv : 0 < v) (he : balance k t u = 1) :
    objective k t v - objective k t u =
      (v - u) ^ 2 * (1 / (u ^ 2 * v) + 2 * k * (1 - t) / ((2 + u) ^ 2 * (2 + v))) := by
  have h : 1 + k * slope t u - 1 / u ^ 2 = 0 := by
    rw [sub_eq_zero, eq_div_iff (by positivity), mul_comm]
    exact he
  calc
    _ = (v - u) ^ 2 * (1 / (u ^ 2 * v) + 2 * k * (1 - t) / ((2 + u) ^ 2 * (2 + v))) +
        (v - u) * (1 + k * slope t u - 1 / u ^ 2) := by
      unfold objective slope
      field_simp
      ring
    _ = _ := by rw [h, mul_zero, add_zero]

theorem reciprocal_mem (hn : 1 ≤ n) : 1 / n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by have : 0 < n := by linarith
      positivity, div_le_self zero_le_one hn⟩

theorem optimal_mem (hn : 1 ≤ n) (ha : 0 < a) :
    optimal n a ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hn' : 0 < n := by linarith
  let u := odds (a * n ^ 2) (1 / n)
  obtain ⟨⟨hu, _⟩, he⟩ := odds_spec (show 0 ≤ a * n ^ 2 by positivity) (reciprocal_mem hn)
  have hp : 0 < u := hu
  have hs : 0 < slope (1 / n) u := by linarith [slope_lower (reciprocal_mem hn).1 hp.le]
  have hh : u ^ 2 * (1 + a * n ^ 2 * slope (1 / n) u) = 1 := he
  have hl : u < 1 := by nlinarith [show 0 < u ^ 2 * (a * n ^ 2 * slope (1 / n) u) by positivity]
  change u / (1 + u) ∈ Set.Ioo (0 : ℝ) (1 / 2)
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Strict global minimality on all admissible rates. -/
theorem optimal_strict (hn : 1 ≤ n) (ha : 0 < a)
    {r : ℝ} (hr : 0 < r) (hu : r < 1) (hne : r ≠ optimal n a) :
    cost n a (optimal n a) < cost n a r := by
  let u := odds (a * n ^ 2) (1 / n)
  let v := r / (1 - r)
  have hp : 0 < 1 - r := by linarith
  have hv : 0 < v := div_pos hr hp
  have er : rate v = r := by
    unfold rate
    rw [show 1 + v = 1 / (1 - r) by unfold v; field_simp; ring]
    unfold v
    field_simp
  have ne : v ≠ u := fun e => hne (er.symm.trans (congrArg rate e))
  have hk : 0 ≤ a * n ^ 2 := by positivity
  have ht := reciprocal_mem hn
  have ho := odds_spec hk ht
  have h : 0 < u := ho.1.1
  rw [← er]
  apply lt_of_mul_lt_mul_left _ ha.le
  rw [optimal, rescale hn ha h, rescale hn ha hv, ← sub_pos, gap h hv ho.2]
  have := sub_nonneg.mpr ht.2
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    (add_pos_of_pos_of_nonneg (by positivity) (by positivity))

end Hstar.Refresh
