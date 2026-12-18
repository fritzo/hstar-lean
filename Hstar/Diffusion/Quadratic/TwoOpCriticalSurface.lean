module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Two-operation toy critical surface: left-erasing `app` and absorbing `join`

Analyzes the exact 2D demanded-child critical surface for a two-operation
quotient algebra combining left-erasing application (`e x = e`) and two-sided
absorbing join (`e ⊔ y = x ⊔ e = e`), parameterized by total binary probability
`p ∈ (0, 1)`, join fraction `θ ∈ [0, 1]`, and top reset probability `m₀ ∈ (0, 1)`.

For stationary top probability `t > 0` solving
`p θ t^2 + (1 - p - p θ) t = (1 - p) m₀`, the demanded-child branching rate is
`R = p (2 - (1 + θ) t)`. We prove:

1. Exact sign characterization (`twoOp_rate_lt_one_iff`, `twoOp_rate_eq_one_iff`,
   `twoOp_rate_gt_one_iff`): for `p ≥ 1/2`, `R < 1` (resp. `= 1`, `> 1`) iff
   `(2p - 1)(1 - p(1 + θ^2)) / (p(1 + θ)^2) < (1 - p) m₀` (resp. `=`, `>`).
2. **Join-only global subcriticality** (`join_only_always_subcritical`): at `θ = 1`,
   `R < 1` for every `p ∈ (0, 1)` and `m₀ > 0`.
3. **Re-entrant subcriticality** (`twoOp_reentrant_subcritical`): for every
   `θ ∈ (0, 1]` and `m₀ > 0`, whenever `p ≥ 1 / (1 + θ^2)`, `R < 1` — pushing
   `p` high enough amplifies two-sided top absorption faster than branching,
   closing the supercritical region into a bounded dome.
4. **Explicit three-phase ray witness** (`twoOp_three_phase_ray`): at
   `θ = 1/2, m₀ = 1/20`, `p = 1/2` is subcritical (`R < 1`), `p = 13/20` is
   supercritical (`R > 1`), and `p = 17/20` is re-entrantly subcritical (`R < 1`).
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

/-- Stationary top-mass equation `p θ t^2 + (1 - p - p θ) t = (1 - p) m₀`. -/
def TwoOpStationary (p θ m₀ t : ℝ) : Prop :=
  p * θ * t ^ 2 + (1 - p - p * θ) * t = (1 - p) * m₀

/-- Exact demanded-child branching rate `R = p (2 - (1 + θ) t)`. -/
def twoOpRate (p θ t : ℝ) : ℝ :=
  p * (2 - (1 + θ) * t)

/-- Closed-form stationary top probability `t(p, θ, m₀)` for `θ > 0`. -/
def twoOpTopMass (p θ m₀ : ℝ) : ℝ :=
  (-(1 - p - p * θ) + Real.sqrt ((1 - p - p * θ) ^ 2 + 4 * (p * θ) * ((1 - p) * m₀))) /
    (2 * (p * θ))

/-- Exact critical-surface residual `(2p - 1)(1 - p(1 + θ^2)) / (p(1 + θ)^2)`. -/
def twoOpCritLHS (p θ : ℝ) : ℝ :=
  (2 * p - 1) * (1 - p * (1 + θ ^ 2)) / (p * (1 + θ) ^ 2)

/-- For `p, m₀ ∈ (0, 1)` and `θ > 0`, `twoOpTopMass p θ m₀` is strictly in `(0, 1)` and
solves `TwoOpStationary`. -/
theorem twoOpTopMass_spec {p θ m₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ0 : 0 < θ) (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    0 < twoOpTopMass p θ m₀ ∧ twoOpTopMass p θ m₀ < 1 ∧
      TwoOpStationary p θ m₀ (twoOpTopMass p θ m₀) := by
  set a := p * θ
  set b := 1 - p - p * θ
  set c := (1 - p) * m₀
  have ha : 0 < a := mul_pos hp0 hθ0
  have hc : 0 < c := mul_pos (sub_pos.mpr hp1) hm0
  have hdisc_pos : 0 < b ^ 2 + 4 * a * c := by positivity
  have hsq : Real.sqrt (b ^ 2 + 4 * a * c) ^ 2 = b ^ 2 + 4 * a * c :=
    Real.sq_sqrt hdisc_pos.le
  have hrt_gt_abs : |b| < Real.sqrt (b ^ 2 + 4 * a * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
  have hpos : 0 < twoOpTopMass p θ m₀ := by
    unfold twoOpTopMass
    apply div_pos _ (by positivity)
    change 0 < -b + Real.sqrt (b ^ 2 + 4 * a * c)
    have : b ≤ |b| := le_abs_self b
    linarith
  have hlt1 : twoOpTopMass p θ m₀ < 1 := by
    unfold twoOpTopMass
    rw [div_lt_one (by positivity)]
    have hsum : 0 < b + 2 * a := by dsimp [a, b]; linarith
    have hlt_sq : b ^ 2 + 4 * a * c < (b + 2 * a) ^ 2 := by
      have : c < 1 - p := by dsimp [c]; nlinarith
      have : b + a = 1 - p := by dsimp [a, b]; ring
      nlinarith
    have hrt_lt : Real.sqrt (b ^ 2 + 4 * a * c) < b + 2 * a := by
      rw [← Real.sqrt_sq hsum.le]
      exact Real.sqrt_lt_sqrt hdisc_pos.le hlt_sq
    linarith
  have hstat : TwoOpStationary p θ m₀ (twoOpTopMass p θ m₀) := by
    unfold TwoOpStationary twoOpTopMass
    set D := Real.sqrt (b ^ 2 + 4 * a * c)
    change a * ((-b + D) / (2 * a)) ^ 2 + b * ((-b + D) / (2 * a)) = c
    field_simp [ha.ne']
    nlinarith [hsq]
  exact ⟨hpos, hlt1, hstat⟩

/-- Key monotonicity of the stationary quadratic at any positive root `t > 0`:
for any `t₀ ≥ 0`, the sign of `t₀ - t` matches the sign of
`p θ t₀^2 + (1 - p - p θ) t₀ - (1 - p) m₀`. -/
private theorem stationary_quad_sign {p θ m₀ t t₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hθ0 : 0 ≤ θ) (hm0 : 0 < m₀)
    (ht0 : 0 < t) (ht₀0 : 0 ≤ t₀) (hstat : TwoOpStationary p θ m₀ t) :
    (p * θ * t₀ ^ 2 + (1 - p - p * θ) * t₀ - (1 - p) * m₀) =
      (t₀ - t) * (p * θ * (t₀ + t) + (1 - p - p * θ)) ∧
    0 < p * θ * (t₀ + t) + (1 - p - p * θ) := by
  have hc : 0 < (1 - p) * m₀ := mul_pos (sub_pos.mpr hp1) hm0
  unfold TwoOpStationary at hstat
  constructor
  · rw [← hstat]; ring
  · have hmul : t * (p * θ * (t₀ + t) + (1 - p - p * θ)) =
        (1 - p) * m₀ + p * θ * t * t₀ := by
      linarith [hstat]
    have hrhs : 0 < (1 - p) * m₀ + p * θ * t * t₀ := by
      have : 0 ≤ p * θ * t * t₀ := by positivity
      linarith
    exact pos_of_mul_pos_right (hmul ▸ hrhs) ht0.le

/-- Algebraic evaluation of the stationary quadratic at the critical threshold
`t₀ = (2p - 1) / (p(1 + θ))`. -/
private theorem stationary_quad_at_crit {p θ : ℝ} (hp0 : 0 < p) (hθ0 : 0 ≤ θ) :
    let t₀ := (2 * p - 1) / (p * (1 + θ))
    p * θ * t₀ ^ 2 + (1 - p - p * θ) * t₀ = twoOpCritLHS p θ := by
  intro t₀
  have h1θ : 0 < 1 + θ := by linarith
  dsimp [t₀, twoOpCritLHS]
  field_simp [hp0.ne', h1θ.ne']
  ring

/-- Exact subcriticality characterization on the two-operation surface:
for `1/2 ≤ p < 1`, `R < 1 ↔ twoOpCritLHS p θ < (1 - p) * m₀`. -/
theorem twoOp_rate_lt_one_iff {p θ m₀ t : ℝ}
    (hp_half : 1 / 2 ≤ p) (hp1 : p < 1) (hθ0 : 0 ≤ θ) (hm0 : 0 < m₀)
    (ht0 : 0 < t) (hstat : TwoOpStationary p θ m₀ t) :
    twoOpRate p θ t < 1 ↔ twoOpCritLHS p θ < (1 - p) * m₀ := by
  have hp0 : 0 < p := by linarith
  have h1θ : 0 < 1 + θ := by linarith
  let t₀ := (2 * p - 1) / (p * (1 + θ))
  have ht₀0 : 0 ≤ t₀ := div_nonneg (by linarith) (mul_pos hp0 h1θ).le
  have ⟨hfac, hpos⟩ := stationary_quad_sign hp0 hp1 hθ0 hm0 ht0 ht₀0 hstat
  have heval := stationary_quad_at_crit hp0 hθ0
  rw [heval] at hfac
  have hR_iff : twoOpRate p θ t < 1 ↔ t₀ < t := by
    unfold twoOpRate
    dsimp [t₀]
    rw [div_lt_iff₀ (mul_pos hp0 h1θ)]
    constructor <;> intro h <;> nlinarith
  rw [hR_iff]
  constructor
  · intro hlt
    have : (t₀ - t) * (p * θ * (t₀ + t) + (1 - p - p * θ)) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos
    linarith
  · intro hlt
    have hneg : (t₀ - t) * (p * θ * (t₀ + t) + (1 - p - p * θ)) < 0 := by linarith
    by_contra hge
    have hnn : 0 ≤ t₀ - t := sub_nonneg.mpr (le_of_not_gt hge)
    linarith [mul_nonneg hnn hpos.le]

/-- Exact supercriticality characterization on the two-operation surface:
for `1/2 ≤ p < 1`, `1 < R ↔ (1 - p) * m₀ < twoOpCritLHS p θ`. -/
theorem twoOp_rate_gt_one_iff {p θ m₀ t : ℝ}
    (hp_half : 1 / 2 ≤ p) (hp1 : p < 1) (hθ0 : 0 ≤ θ) (hm0 : 0 < m₀)
    (ht0 : 0 < t) (hstat : TwoOpStationary p θ m₀ t) :
    1 < twoOpRate p θ t ↔ (1 - p) * m₀ < twoOpCritLHS p θ := by
  have hp0 : 0 < p := by linarith
  have h1θ : 0 < 1 + θ := by linarith
  let t₀ := (2 * p - 1) / (p * (1 + θ))
  have ht₀0 : 0 ≤ t₀ := div_nonneg (by linarith) (mul_pos hp0 h1θ).le
  have ⟨hfac, hpos⟩ := stationary_quad_sign hp0 hp1 hθ0 hm0 ht0 ht₀0 hstat
  have heval := stationary_quad_at_crit hp0 hθ0
  rw [heval] at hfac
  have hR_iff : 1 < twoOpRate p θ t ↔ t < t₀ := by
    unfold twoOpRate
    dsimp [t₀]
    rw [lt_div_iff₀ (mul_pos hp0 h1θ)]
    constructor <;> intro h <;> nlinarith
  rw [hR_iff]
  constructor
  · intro hlt
    have : 0 < (t₀ - t) * (p * θ * (t₀ + t) + (1 - p - p * θ)) :=
      mul_pos (sub_pos.mpr hlt) hpos
    linarith
  · intro hlt
    have hpos' : 0 < (t₀ - t) * (p * θ * (t₀ + t) + (1 - p - p * θ)) := by linarith
    by_contra hge
    have hnp : t₀ - t ≤ 0 := sub_nonpos.mpr (le_of_not_gt hge)
    linarith [mul_nonpos_of_nonpos_of_nonneg hnp hpos.le]

/-- Exact criticality characterization on the two-operation surface:
for `1/2 ≤ p < 1`, `R = 1 ↔ twoOpCritLHS p θ = (1 - p) * m₀`. -/
theorem twoOp_rate_eq_one_iff {p θ m₀ t : ℝ}
    (hp_half : 1 / 2 ≤ p) (hp1 : p < 1) (hθ0 : 0 ≤ θ) (hm0 : 0 < m₀)
    (ht0 : 0 < t) (hstat : TwoOpStationary p θ m₀ t) :
    twoOpRate p θ t = 1 ↔ twoOpCritLHS p θ = (1 - p) * m₀ := by
  have hlt := twoOp_rate_lt_one_iff hp_half hp1 hθ0 hm0 ht0 hstat
  have hgt := twoOp_rate_gt_one_iff hp_half hp1 hθ0 hm0 ht0 hstat
  constructor
  · intro heq
    have h1 : ¬ twoOpCritLHS p θ < (1 - p) * m₀ := fun h => by linarith [hlt.mpr h]
    have h2 : ¬ (1 - p) * m₀ < twoOpCritLHS p θ := fun h => by linarith [hgt.mpr h]
    linarith
  · intro heq
    have h1 : ¬ twoOpRate p θ t < 1 := fun h => by linarith [hlt.mp h]
    have h2 : ¬ 1 < twoOpRate p θ t := fun h => by linarith [hgt.mp h]
    linarith

/-- Re-entrant subcriticality: for any `θ ∈ (0, 1]` and `m₀ > 0`, whenever
`1 / (1 + θ^2) ≤ p < 1`, two-sided join absorption dominates branching and `R < 1`. -/
theorem twoOp_reentrant_subcritical {p θ m₀ t : ℝ}
    (hp1 : p < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hm0 : 0 < m₀)
    (hp_hi : 1 / (1 + θ ^ 2) ≤ p)
    (ht0 : 0 < t) (hstat : TwoOpStationary p θ m₀ t) :
    twoOpRate p θ t < 1 := by
  have h1θ2_pos : 0 < 1 + θ ^ 2 := by positivity
  have h1θ2_le : 1 + θ ^ 2 ≤ 2 := by nlinarith
  have hp_half : 1 / 2 ≤ p := by
    have : (1 / 2 : ℝ) ≤ 1 / (1 + θ ^ 2) :=
      one_div_le_one_div_of_le h1θ2_pos h1θ2_le
    linarith
  rw [twoOp_rate_lt_one_iff hp_half hp1 hθ0.le hm0 ht0 hstat]
  have hnum_le : (2 * p - 1) * (1 - p * (1 + θ ^ 2)) ≤ 0 := by
    have h1 : 0 ≤ 2 * p - 1 := by linarith
    have h2 : 1 - p * (1 + θ ^ 2) ≤ 0 := by
      have := (div_le_iff₀ h1θ2_pos).mp hp_hi
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hden_pos : 0 < p * (1 + θ) ^ 2 := by positivity
  have hlhs_le : twoOpCritLHS p θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum_le hden_pos.le
  have hrhs_pos : 0 < (1 - p) * m₀ := mul_pos (sub_pos.mpr hp1) hm0
  linarith

/-- Join-only global subcriticality: at `θ = 1`, `R < 1` for EVERY `p ∈ (0, 1)` and `m₀ > 0`. -/
theorem join_only_always_subcritical {p m₀ t : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hm0 : 0 < m₀)
    (ht0 : 0 < t) (hstat : TwoOpStationary p 1 m₀ t) :
    twoOpRate p 1 t < 1 := by
  by_cases hp_half : 1 / 2 ≤ p
  · exact twoOp_reentrant_subcritical hp1 zero_lt_one le_rfl hm0 (by norm_num; exact hp_half) ht0 hstat
  · unfold twoOpRate
    nlinarith

/-- Explicit three-phase ray witness at `θ = 1/2, m₀ = 1/20`:
- `p = 1/2`: subcritical (`R < 1`),
- `p = 13/20`: supercritical (`R > 1`),
- `p = 17/20`: re-entrantly subcritical (`R < 1`). -/
theorem twoOp_three_phase_ray :
    twoOpRate (1 / 2) (1 / 2) (twoOpTopMass (1 / 2) (1 / 2) (1 / 20)) < 1 ∧
    1 < twoOpRate (13 / 20) (1 / 2) (twoOpTopMass (13 / 20) (1 / 2) (1 / 20)) ∧
    twoOpRate (17 / 20) (1 / 2) (twoOpTopMass (17 / 20) (1 / 2) (1 / 20)) < 1 := by
  have h1 := twoOpTopMass_spec (p := 1 / 2) (θ := 1 / 2) (m₀ := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := twoOpTopMass_spec (p := 13 / 20) (θ := 1 / 2) (m₀ := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := twoOpTopMass_spec (p := 17 / 20) (θ := 1 / 2) (m₀ := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [twoOp_rate_lt_one_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1.1 h1.2.2]
    unfold twoOpCritLHS; norm_num
  · rw [twoOp_rate_gt_one_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2.1 h2.2.2]
    unfold twoOpCritLHS; norm_num
  · exact twoOp_reentrant_subcritical (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h3.1 h3.2.2

end Hstar.Diffusion.Quadratic
