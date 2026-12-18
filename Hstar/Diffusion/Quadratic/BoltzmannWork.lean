module

public import Mathlib.Analysis.Complex.Exponential
meta import Lean.Meta.Tactic.NormCast
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Positivity.Finset

/-!
# Boltzmann near-critical tuning vs. fixed subcritical discovery work

Compares the expected total work (expected leaves generated per hit,
`E_p[L] / μ_p(t)`) to discover a size-`n` target tree under a fixed subcritical
binary PCFG (`p < 1/2`) versus near-critical Boltzmann tuning
`p_n = (1 - 1 / √(2n)) / 2`. Any fixed subcritical grammar incurs an
exponentially growing work penalty `≥ c * exp(n * (1 - 2p)^2) / √(2n)` relative
to the near-critical optimum `O(√n * (4k)^n)`.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

/-- Exact mean leaf count `(1 - p) / (1 - 2p)` of a binary PCFG for `0 ≤ p < 1/2`. -/
def meanLeaves (p : ℝ) : ℝ := (1 - p) / (1 - 2 * p)

theorem meanLeaves_fixed_point {p : ℝ} (hp : 2 * p < 1) :
    meanLeaves p = (1 - p) * 1 + p * (2 * meanLeaves p) := by
  unfold meanLeaves
  have hden : 1 - 2 * p ≠ 0 := by linarith
  apply mul_right_cancel₀ hden
  rw [div_mul_cancel₀ _ hden, add_mul, mul_assoc p, mul_assoc (2 : ℝ), div_mul_cancel₀ _ hden]
  ring

/-- Expected total leaves generated to hit a specific size-`n` tree over `k` uniform leaf
symbols under independent sampling from a subcritical binary PCFG with binary weight `p`. -/
def subcriticalWork (k p : ℝ) (n : ℕ) : ℝ :=
  meanLeaves p / (p ^ (n - 1) * ((1 - p) / k) ^ n)

/-- Exact rewrite of `subcriticalWork` in terms of `(4k)^n` and `(4p(1-p))^n`. -/
theorem subcriticalWork_eq {k p : ℝ} (hk : 0 < k) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    subcriticalWork k p n =
      (p * (1 - p) / (1 - 2 * p)) * ((4 * k) ^ n / (4 * p * (1 - p)) ^ n) := by
  unfold subcriticalWork meanLeaves
  have h1p : 0 < 1 - p := by linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have h4p : 0 < 4 * p * (1 - p) := by positivity
  have hpow : p ^ n = p * p ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  rw [div_pow, mul_pow, mul_pow, mul_pow, hpow]
  field_simp [hk.ne', hp0.ne', h1p.ne', h12p.ne', (pow_pos hp0 _).ne',
    (pow_pos h1p _).ne', (pow_pos hk _).ne', (pow_pos (by norm_num : (0 : ℝ) < 4) _).ne']

/-- Every fixed subcritical PCFG (`0 < p < 1/2`) has expected discovery work at least
`(p(1-p)/(1-2p)) * (4k)^n * exp(n * (1 - 2p)^2)`. -/
theorem subcriticalWork_ge_exp {k p : ℝ} (hk : 0 < k) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    (p * (1 - p) / (1 - 2 * p)) * (4 * k) ^ n * Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) ≤
      subcriticalWork k p n := by
  rw [subcriticalWork_eq hk hp0 hp1 hn]
  have h1p : 0 < 1 - p := by linarith
  have h12p : 0 < 1 - 2 * p := by linarith
  have h4p : 0 < 4 * p * (1 - p) := by positivity
  have hexp_le : 4 * p * (1 - p) ≤ Real.exp (-(1 - 2 * p) ^ 2) := by
    have h1 : 4 * p * (1 - p) = -(1 - 2 * p) ^ 2 + 1 := by ring
    rw [h1]
    exact Real.add_one_le_exp _
  have hpow_le : (4 * p * (1 - p)) ^ n ≤ Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2)) := by
    calc
      (4 * p * (1 - p)) ^ n ≤ Real.exp (-(1 - 2 * p) ^ 2) ^ n :=
        pow_le_pow_left₀ h4p.le hexp_le n
      _ = Real.exp ((n : ℝ) * -(1 - 2 * p) ^ 2) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2)) := by congr 1; ring
  have hinv : Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) ≤ ((4 * p * (1 - p)) ^ n)⁻¹ := by
    have hneg : Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) = (Real.exp (-((n : ℝ) * (1 - 2 * p) ^ 2)))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [hneg]
    exact (inv_le_inv₀ (Real.exp_pos _) (pow_pos h4p n)).mpr hpow_le
  have hpref : 0 ≤ p * (1 - p) / (1 - 2 * p) * (4 * k) ^ n := by positivity
  calc
    p * (1 - p) / (1 - 2 * p) * (4 * k) ^ n * Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2)
      ≤ p * (1 - p) / (1 - 2 * p) * (4 * k) ^ n * ((4 * p * (1 - p)) ^ n)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hpref
    _ = p * (1 - p) / (1 - 2 * p) * ((4 * k) ^ n / (4 * p * (1 - p)) ^ n) := by
        rw [div_eq_mul_inv, mul_assoc]
        ring

/-- Near-critical Boltzmann binary probability `p_n = (1 - 1 / √(2n)) / 2` tuned to target size `n`. -/
def boltzmannP (n : ℕ) : ℝ := (1 - 1 / Real.sqrt (2 * (n : ℝ))) / 2

theorem boltzmannP_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < boltzmannP n ∧ boltzmannP n < 1 / 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : (4 : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hsq : 2 ≤ Real.sqrt (2 * (n : ℝ)) := by
    calc
      (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm
      _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < Real.sqrt (2 * (n : ℝ)) := by linarith
  have hε_pos : 0 < 1 / Real.sqrt (2 * (n : ℝ)) := div_pos zero_lt_one hpos
  have hε_le : 1 / Real.sqrt (2 * (n : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  unfold boltzmannP
  constructor <;> linarith

/-- Near-critical Boltzmann tuning achieves `O(√n * (4k)^n)` expected discovery work. -/
theorem boltzmannWork_le {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 2 ≤ n) :
    subcriticalWork k (boltzmannP n) n ≤ Real.sqrt (2 * (n : ℝ)) * (4 * k) ^ n := by
  have ⟨hp0, hp1⟩ := boltzmannP_bounds hn
  rw [subcriticalWork_eq hk hp0 hp1 (by omega)]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr h2n_pos
  have hsq_sq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt h2n_pos.le
  set ε : ℝ := 1 / Real.sqrt (2 * (n : ℝ))
  have hε_pos : 0 < ε := div_pos zero_lt_one hsq_pos
  have hε_sq : ε ^ 2 = 1 / (2 * (n : ℝ)) := by
    dsimp [ε]; rw [div_pow, one_pow, hsq_sq]
  have h12p : 1 - 2 * boltzmannP n = ε := by unfold boltzmannP; ring
  have h4p : 4 * boltzmannP n * (1 - boltzmannP n) = 1 - ε ^ 2 := by unfold boltzmannP; ring
  have h1mε_pos : 0 < 1 - ε ^ 2 := by
    rw [hε_sq]; rw [sub_pos, div_lt_one h2n_pos]; linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - ε ^ 2) ^ (n - 1) := by
    have hge : (-2 : ℝ) ≤ -(ε ^ 2) := by
      have : ε ^ 2 ≤ 1 := by rw [hε_sq, div_le_one h2n_pos]; linarith
      linarith
    have hb := one_add_mul_le_pow hge (n - 1)
    have hsub : 1 + ((n - 1 : ℕ) : ℝ) * -(ε ^ 2) ≥ 1 / 2 := by
      rw [hε_sq]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hcast]
      have : ((n : ℝ) - 1) / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h2n_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hrew2 : ((n : ℝ) - 1) * -(1 / (2 * (n : ℝ))) = -(((n : ℝ) - 1) / (2 * (n : ℝ))) := by ring
      rw [hrew2]
      linarith
    have hrew : 1 + -(ε ^ 2) = 1 - ε ^ 2 := by ring
    rw [hrew] at hb
    linarith
  have hpow_split : (1 - ε ^ 2) ^ n = (1 - ε ^ 2) * (1 - ε ^ 2) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ, mul_comm]
  have hsimp : boltzmannP n * (1 - boltzmannP n) / (1 - 2 * boltzmannP n) *
      ((4 * k) ^ n / (4 * boltzmannP n * (1 - boltzmannP n)) ^ n) =
      (1 / (4 * ε)) * ((4 * k) ^ n / (1 - ε ^ 2) ^ (n - 1)) := by
    rw [h12p, h4p, hpow_split]
    have hbp : boltzmannP n * (1 - boltzmannP n) = (1 - ε ^ 2) / 4 := by linarith [h4p]
    rw [hbp]
    have hpow_pos : 0 < (1 - ε ^ 2) ^ (n - 1) := pow_pos h1mε_pos _
    field_simp [hε_pos.ne', h1mε_pos.ne', hpow_pos.ne']
  rw [hsimp]
  have hdiv_le : (4 * k) ^ n / (1 - ε ^ 2) ^ (n - 1) ≤ 2 * (4 * k) ^ n := by
    have hpow_pos : 0 < (1 - ε ^ 2) ^ (n - 1) := pow_pos h1mε_pos _
    rw [div_le_iff₀ hpow_pos]
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 4 * k) n]
  have h14ε : 1 / (4 * ε) = Real.sqrt (2 * (n : ℝ)) / 4 := by
    dsimp [ε]; field_simp [hsq_pos.ne']
  rw [h14ε]
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 4 * k) n]

/-- Exponential discovery-work separation: every fixed subcritical PCFG (`0 < p < 1/2`)
pays at least `(p(1-p)/(1-2p)) * exp(n * (1-2p)^2) / √(2n)` times the work of
near-critical Boltzmann tuning. -/
theorem boltzmann_exponential_separation {k p : ℝ} (hk : 0 < k) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {n : ℕ} (hn : 2 ≤ n) :
    (p * (1 - p) / (1 - 2 * p)) * (Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) / Real.sqrt (2 * (n : ℝ))) ≤
      subcriticalWork k p n / subcriticalWork k (boltzmannP n) n := by
  have ⟨hbp0, hbp1⟩ := boltzmannP_bounds hn
  have hbw_pos : 0 < subcriticalWork k (boltzmannP n) n := by
    rw [subcriticalWork_eq hk hbp0 hbp1 (by omega)]
    have : 0 < 1 - boltzmannP n := by linarith
    have : 0 < 1 - 2 * boltzmannP n := by linarith
    positivity
  have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := by
    apply Real.sqrt_pos.mpr
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h4k_pos : 0 < (4 * k) ^ n := pow_pos (by positivity) n
  have hlo := subcriticalWork_ge_exp hk hp0 hp1 (by omega : 1 ≤ n)
  have hhi := boltzmannWork_le hk hn
  rw [le_div_iff₀ hbw_pos]
  calc
    p * (1 - p) / (1 - 2 * p) * (Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) / Real.sqrt (2 * (n : ℝ))) *
        subcriticalWork k (boltzmannP n) n
      ≤ p * (1 - p) / (1 - 2 * p) * (Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) / Real.sqrt (2 * (n : ℝ))) *
          (Real.sqrt (2 * (n : ℝ)) * (4 * k) ^ n) :=
        mul_le_mul_of_nonneg_left hhi (by
          have : 0 < 1 - p := by linarith
          have : 0 < 1 - 2 * p := by linarith
          positivity)
    _ = p * (1 - p) / (1 - 2 * p) * (4 * k) ^ n * Real.exp ((n : ℝ) * (1 - 2 * p) ^ 2) := by
        field_simp [hsq_pos.ne']
    _ ≤ subcriticalWork k p n := hlo

end Hstar.Diffusion.Quadratic
