module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hstar.Angelic.Complexity
import Mathlib.Tactic.Positivity.Finset

/-!
# Logarithmic surprise counts and adaptive attempts

The logarithmic surprise count gives an explicit polynomial bound when
routine errors have bounded total size. For adaptive attempts, conditional
success probabilities given preceding failures determine the survival
products even when the trials use different oracles.
-/

@[expose] public section

namespace Hstar.Angelic

open Finset
open scoped ENNReal

/-- If `δ` times the routine count is at most `C`, and the surprise count is
at most `A log D` for size `D ≥ 1`, the reciprocal success probability
has an explicit polynomial bound for fixed `C`, `A`, and `p₀`. -/
theorem logarithmic_surprises_polynomial (routine surprise : List ℝ)
    {D δ p₀ p C A : ℝ} (hD : 1 ≤ D) (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2)
    (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1)
    (hr : ∀ r ∈ routine, 1 - δ ≤ r) (hs : ∀ s ∈ surprise, p₀ ≤ s)
    (hp : routine.prod * surprise.prod ≤ p)
    (hC : δ * routine.length ≤ C) (hA : (surprise.length : ℝ) ≤ A * Real.log D) :
    p⁻¹ ≤ Real.exp (2 * C) * D ^ (A * Real.log p₀⁻¹) := by
  apply (surprise_attempts_le routine surprise hδ hhalf hp₀ hr hs hp).trans
  have hlog : 0 ≤ Real.log p₀⁻¹ :=
    Real.log_nonneg (by simpa using inv_anti₀ hp₀ hp₁)
  have hpow : (p₀⁻¹) ^ surprise.length =
      Real.exp (surprise.length * Real.log p₀⁻¹) := by
    rw [Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hp₀)]
  rw [div_eq_mul_inv, ← inv_pow, hpow, Real.rpow_def_of_pos (by linarith : 0 < D)]
  apply mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (Real.exp_pos _).le
  calc
    (surprise.length : ℝ) * Real.log p₀⁻¹ ≤ (A * Real.log D) * Real.log p₀⁻¹ :=
      mul_le_mul_of_nonneg_right hA hlog
    _ = Real.log D * (A * Real.log p₀⁻¹) := by ring

/-- Expected number of attempts, including success. `P j` is the
conditional probability of success at attempt `j`, given that all
preceding attempts failed. -/
noncomputable def adaptiveAttempts (P : Nat → ℝ) : ℝ≥0∞ :=
  ∑' n : Nat, ENNReal.ofReal (∏ j ∈ range n, (1 - P j))

/-- Improving conditional success on each attempt stochastically improves
the attempt count. This applies with an adaptive oracle. -/
theorem adaptiveAttempts_le {P Q : Nat → ℝ} (hQ : ∀ j, Q j ≤ 1) (hPQ : ∀ j, P j ≤ Q j) :
    adaptiveAttempts Q ≤ adaptiveAttempts P :=
  ENNReal.tsum_le_tsum fun _ => ENNReal.ofReal_le_ofReal
    (prod_le_prod₀ (fun j _ => sub_nonneg.mpr (hQ j)) (fun j _ => sub_le_sub_left (hPQ j) _))

/-- If a fixed winning path has initial cross-entropy `H`, a cumulative
gain `gain j` on that path gives a success lower bound
`exp (gain j - H)` on attempt `j`. The corresponding survival products
bound actual remaining attempts and improve pointwise with gain. -/
theorem adaptiveAttempts_le_of_gain (P : Nat → ℝ) (H : ℝ) (gain : Nat → ℝ)
    (hP : ∀ j, P j ≤ 1) (hgain : ∀ j, Real.exp (gain j - H) ≤ P j) :
    adaptiveAttempts P ≤ adaptiveAttempts (fun j => Real.exp (gain j - H)) :=
  adaptiveAttempts_le hP hgain

end Hstar.Angelic
