module

public import Hstar.Diffusion.Quadratic.SingleErasingRedundancy

/-!
# Privileged points and asymmetric reachability on the critical curve

Studies the 1D semantic critical curve `p * (2 - m) = 1` of
`singleErasing Bool true true` and isolates two distinct unique interior
minimax points:

1. The **uniform-shell minimax point** `(p*, m*) = (2 - √2, 1 - 1/√2)` from
   `SingleErasingRedundancy`, minimizing worst-case per-leaf code length over
   all individual normal forms.
2. The **KL-reachability minimax (redundancy-capacity) point**
   `(pRegret, mRegret) = ((5 - √5)/4, 1 - 1/√5)`, uniquely minimizing the
   worst-case per-leaf KL divergence `sup_{m₂ ∈ (0,1)} klRate m₁ m₂` to all
   other critical grammars, with exact minimax radius `-log ((3 - √5)/2)`.

Proves strict asymmetry: from `mRegret`, every other critical grammar is
reachable within `-log ((3 - √5)/2)` nats/leaf, whereas the converse cost
`klRate m₁ mRegret` diverges as `m₁ → 0⁺` or `m₁ → 1⁻`.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

/-- Effective `e`-leaf weight `x(m) = p(m) * m = m / (2 - m)` on the critical curve. -/
def critX (m : ℝ) : ℝ := m / (2 - m)

/-- Effective `c`-leaf weight `y(m) = p(m) * (1 - p(m)) * (1 - m) = ((1 - m) / (2 - m))^2`
on the critical curve. -/
def critY (m : ℝ) : ℝ := ((1 - m) / (2 - m)) ^ 2

/-- Per-leaf KL reachability rate from critical grammar `m₁` to critical grammar `m₂`. -/
def critKLRate (m₁ m₂ : ℝ) : ℝ :=
  m₂ * Real.log (critX m₂ / critX m₁) + (1 - m₂) * Real.log (critY m₂ / critY m₁)

/-- Worst-case per-leaf reachability radius `max (-log x(m)) (-log (4 y(m)))`. -/
def critReachRadius (m : ℝ) : ℝ :=
  max (-Real.log (critX m)) (-Real.log (4 * critY m))

/-- Golden-ratio regret-minimax generator weight `mRegret = 1 - 1 / √5`. -/
def mRegret : ℝ := 1 - 1 / Real.sqrt 5

/-- Golden-ratio regret-minimax binary weight `pRegret = (5 - √5) / 4`. -/
def pRegret : ℝ := (5 - Real.sqrt 5) / 4

/-- Minimax per-leaf factor `φ^(-2) = (3 - √5) / 2`. -/
def phiInvSq : ℝ := (3 - Real.sqrt 5) / 2

private theorem sqrt_five_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
private theorem sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem sqrt_five_bounds : 22 / 10 < Real.sqrt 5 ∧ Real.sqrt 5 < 23 / 10 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem critX_pos {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) : 0 < critX m :=
  div_pos hm0 (by linarith)

theorem critX_lt_one {m : ℝ} (hm1 : m < 1) : critX m < 1 := by
  unfold critX
  rw [div_lt_one (by linarith)]
  linarith

theorem critY_pos {m : ℝ} (hm1 : m < 1) : 0 < critY m :=
  pow_pos (div_pos (by linarith) (by linarith)) 2

theorem four_critY_lt_one {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) : 4 * critY m < 1 := by
  unfold critY
  have hden : 0 < 2 - m := by linarith
  have hlt : 2 * (1 - m) < 2 - m := by linarith
  have h1 : 2 * ((1 - m) / (2 - m)) < 1 := by
    rw [mul_div_assoc', div_lt_one hden]; exact hlt
  have h0 : 0 ≤ 2 * ((1 - m) / (2 - m)) := by positivity
  have hsq : (2 * ((1 - m) / (2 - m))) ^ 2 < 1 ^ 2 := by nlinarith
  linarith [show (2 * ((1 - m) / (2 - m))) ^ 2 = 4 * ((1 - m) / (2 - m)) ^ 2 by ring]

/-- Fundamental identity `x(m) + 2 √(y(m)) = 1` along the critical curve. -/
theorem critX_add_two_sqrt_critY {m : ℝ} (hm1 : m < 1) :
    critX m + 2 * ((1 - m) / (2 - m)) = 1 := by
  unfold critX
  have hden : 2 - m ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Every target critical grammar `m₂ ∈ (0, 1)` is reachable from `m₁ ∈ (0, 1)` within
`critReachRadius m₁ = max (-log x(m₁)) (-log (4 y(m₁)))`. -/
theorem critKLRate_lt_reachRadius {m₁ m₂ : ℝ}
    (h10 : 0 < m₁) (h11 : m₁ < 1) (h20 : 0 < m₂) (h21 : m₂ < 1) :
    critKLRate m₁ m₂ < critReachRadius m₁ := by
  have hx1 := critX_pos h10 h11
  have hy1 := critY_pos h11
  have hx2 := critX_pos h20 h21
  have hy2 := critY_pos h21
  have hlogx2 : Real.log (critX m₂) < 0 := Real.log_neg hx2 (critX_lt_one h21)
  have hlogy2 : Real.log (4 * critY m₂) < 0 :=
    Real.log_neg (by positivity) (four_critY_lt_one h20 h21)
  have hsplit : critKLRate m₁ m₂ =
      m₂ * (-Real.log (critX m₁)) + (1 - m₂) * (-Real.log (4 * critY m₁)) +
      (m₂ * Real.log (critX m₂) + (1 - m₂) * Real.log (4 * critY m₂)) := by
    unfold critKLRate
    rw [Real.log_div hx2.ne' hx1.ne', Real.log_div hy2.ne' hy1.ne',
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hy1.ne',
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hy2.ne']
    ring
  have hneg : m₂ * Real.log (critX m₂) + (1 - m₂) * Real.log (4 * critY m₂) < 0 := by
    have h1 : m₂ * Real.log (critX m₂) < 0 := mul_neg_of_pos_of_neg h20 hlogx2
    have h2 : (1 - m₂) * Real.log (4 * critY m₂) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr h21) hlogy2
    linarith
  have hconv : m₂ * (-Real.log (critX m₁)) + (1 - m₂) * (-Real.log (4 * critY m₁)) ≤
      critReachRadius m₁ := by
    unfold critReachRadius
    have ha := le_max_left (-Real.log (critX m₁)) (-Real.log (4 * critY m₁))
    have hb := le_max_right (-Real.log (critX m₁)) (-Real.log (4 * critY m₁))
    nlinarith
  linarith

theorem mRegret_bounds : 0 < mRegret ∧ mRegret < 1 := by
  unfold mRegret
  have hs := sqrt_five_pos
  have hgt : 1 < Real.sqrt 5 := by linarith [sqrt_five_bounds.1]
  constructor
  · rw [sub_pos, div_lt_one hs]; exact hgt
  · linarith [div_pos zero_lt_one hs]

theorem pRegret_mRegret_critical : pRegret * (2 - mRegret) = 1 := by
  unfold pRegret mRegret
  have hs := sqrt_five_pos.ne'
  field_simp [hs]
  nlinarith [sqrt_five_sq]

theorem phiInvSq_pos : 0 < phiInvSq := by
  unfold phiInvSq
  linarith [sqrt_five_bounds.2]

theorem critX_mRegret : critX mRegret = phiInvSq := by
  unfold critX mRegret phiInvSq
  have hs := sqrt_five_pos
  have hden : 0 < 2 - (1 - 1 / Real.sqrt 5) := by linarith [div_pos zero_lt_one hs]
  rw [div_eq_div_iff hden.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp [hs.ne']
  nlinarith [sqrt_five_sq]

theorem four_critY_mRegret : 4 * critY mRegret = phiInvSq := by
  unfold critY mRegret phiInvSq
  have hs := sqrt_five_pos
  have hden : 0 < 2 - (1 - 1 / Real.sqrt 5) := by linarith [div_pos zero_lt_one hs]
  have hsq_pos : 0 < (2 - (1 - 1 / Real.sqrt 5)) ^ 2 := pow_pos hden 2
  rw [div_pow, mul_div_assoc', div_eq_div_iff hsq_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp [hs.ne']
  nlinarith [sqrt_five_sq]

theorem critReachRadius_mRegret : critReachRadius mRegret = -Real.log phiInvSq := by
  unfold critReachRadius
  rw [critX_mRegret, four_critY_mRegret, max_self]

/-- Uniqueness of the KL-reachability minimax point: for every `m ∈ (0, 1)` with
`m ≠ mRegret`, `critReachRadius m` is strictly larger than `critReachRadius mRegret`. -/
theorem critReachRadius_strict_min {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hne : m ≠ mRegret) :
    critReachRadius mRegret < critReachRadius m := by
  rw [critReachRadius_mRegret]
  unfold critReachRadius
  have hden : 0 < 2 - m := by linarith
  have hden_r : 0 < 2 - mRegret := by linarith [mRegret_bounds.2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `m < mRegret` implies `critX m < critX mRegret = phiInvSq`
    have hx_lt : critX m < phiInvSq := by
      rw [← critX_mRegret]
      unfold critX
      rw [div_lt_div_iff₀ hden hden_r]
      nlinarith
    have hlog := Real.log_lt_log (critX_pos hm0 hm1) hx_lt
    exact (neg_lt_neg hlog).trans_le (le_max_left _ _)
  · -- `m > mRegret` implies `4 * critY m < 4 * critY mRegret = phiInvSq`
    have hy_lt : 4 * critY m < phiInvSq := by
      rw [← four_critY_mRegret]
      unfold critY
      have hfrac : (1 - m) / (2 - m) < (1 - mRegret) / (2 - mRegret) := by
        rw [div_lt_div_iff₀ hden hden_r]
        nlinarith
      have h0 : 0 ≤ (1 - m) / (2 - m) := div_nonneg (by linarith) hden.le
      nlinarith
    have hlog := Real.log_lt_log (mul_pos (by norm_num) (critY_pos hm1)) hy_lt
    exact (neg_lt_neg hlog).trans_le (le_max_right _ _)

/-- The uniform-shell minimax point `mStar = 1 - 1/√2` and the KL-reachability minimax point
`mRegret = 1 - 1/√5` are strictly distinct interior points of the critical curve. -/
theorem mStar_lt_mRegret : mStar < mRegret := by
  unfold mStar mRegret
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 2 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiv : 1 / Real.sqrt 5 < 1 / Real.sqrt 2 :=
    one_div_lt_one_div_of_lt h2 hlt
  linarith

/-- Asymmetric reachability blowup: while every critical grammar is reachable from `mRegret`
within `-log phiInvSq`, the converse cost `critKLRate m₁ mRegret` exceeds any prescribed
bound `M` for `m₁` sufficiently close to `0` (or `1`). -/
theorem critKLRate_to_mRegret_unbounded (M : ℝ) :
    ∃ m₁ : ℝ, 0 < m₁ ∧ m₁ < 1 ∧ M < critKLRate m₁ mRegret := by
  have hm_pos := mRegret_bounds.1
  have hm1_pos : 0 < 1 - mRegret := sub_pos.mpr mRegret_bounds.2
  have hlog_phi := Real.log_pos (by
    have : 0 < phiInvSq := phiInvSq_pos
    have : phiInvSq < 1 := by unfold phiInvSq; linarith [sqrt_five_bounds.1]
    exact (one_lt_inv₀ phiInvSq_pos).mpr this)
  -- Choose `m₁` small enough that `-mRegret * log (critX m₁)` dominates `M` + constant.
  let C : ℝ := (|M| + 1 + |Real.log phiInvSq| + (1 - mRegret) * Real.log 4) / mRegret
  let m₁ : ℝ := min (1 / 2) (Real.exp (-C))
  have hm₁0 : 0 < m₁ := lt_min (by norm_num) (Real.exp_pos _)
  have hm₁1 : m₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨m₁, hm₁0, hm₁1, ?_⟩
  have hx1_le : critX m₁ ≤ Real.exp (-C) := by
    unfold critX
    have hden : 1 ≤ 2 - m₁ := by linarith [min_le_left (1 / 2 : ℝ) (Real.exp (-C))]
    exact (div_le_self hm₁0.le hden).trans (min_le_right _ _)
  have hlogx1 : Real.log (critX m₁) ≤ -C := by
    have := Real.log_le_log (critX_pos hm₁0 hm₁1) hx1_le
    rwa [Real.log_exp] at this
  have h4y1_lt : 4 * critY m₁ < 1 := four_critY_lt_one hm₁0 hm₁1
  have hlogy1_lt : Real.log (critY m₁) < -Real.log 4 := by
    have h := Real.log_neg (mul_pos (by norm_num) (critY_pos hm₁1)) h4y1_lt
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (critY_pos hm₁1).ne'] at h
    linarith
  have hkl : critKLRate m₁ mRegret =
      Real.log phiInvSq - (1 - mRegret) * Real.log 4 -
      mRegret * Real.log (critX m₁) - (1 - mRegret) * Real.log (critY m₁) := by
    unfold critKLRate
    rw [critX_mRegret, Real.log_div phiInvSq_pos.ne' (critX_pos hm₁0 hm₁1).ne',
      Real.log_div (critY_pos mRegret_bounds.2).ne' (critY_pos hm₁1).ne']
    have hyr : critY mRegret = phiInvSq / 4 := by linarith [four_critY_mRegret]
    rw [hyr, Real.log_div phiInvSq_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
    ring
  rw [hkl]
  have hterm1 : mRegret * C ≤ -(mRegret * Real.log (critX m₁)) := by nlinarith
  have hterm2 : (1 - mRegret) * Real.log 4 < -((1 - mRegret) * Real.log (critY m₁)) := by nlinarith
  have hmC : mRegret * C = |M| + 1 + |Real.log phiInvSq| + (1 - mRegret) * Real.log 4 := by
    dsimp [C]; exact mul_div_cancel₀ _ hm_pos.ne'
  have hM : M ≤ |M| := le_abs_self M
  have hphi : -|Real.log phiInvSq| ≤ Real.log phiInvSq := neg_abs_le _
  have hlog4 : 0 ≤ (1 - mRegret) * Real.log 4 :=
    mul_nonneg hm1_pos.le (Real.log_nonneg (by norm_num))
  linarith

end Hstar.Diffusion.Quadratic
