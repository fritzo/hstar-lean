module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Shared and independent ratio estimators

The change in a raw ratio moment is a covariance with an inverse power
of the denominator. Even for two equiprobable outcomes the sign of the
variance change depends on the coupling.
-/

@[expose] public section

namespace Hstar.Inference.Nested

variable {I : Type*} [Fintype I]

noncomputable def mean (p f : I → ℝ) : ℝ := ∑ i, p i * f i

noncomputable def covariance (p f g : I → ℝ) : ℝ :=
  mean p (fun i => f i * g i) - mean p f * mean p g

/-- For the first moment this compares biases against any common target.
For the second moment it gives the other term needed to compare variances. -/
theorem ratio_moment_gap (p f g : I → ℝ) (k : ℕ) :
    mean p (fun i => (f i / g i) ^ k) -
      mean p (fun i => mean p (fun j => (f i / g j) ^ k)) =
    covariance p (fun i => f i ^ k) (fun i => (g i ^ k)⁻¹) := by
  simp only [covariance, mean, div_eq_mul_inv, mul_pow, inv_pow]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Exact finite-sample bias of a shared ratio. Unbiased numerator and
denominator estimates suffice only when this covariance vanishes. -/
theorem ratio_bias (p f g : I → ℝ) (hg : ∀ i, g i ≠ 0) (hm : mean p g ≠ 0) :
    mean p (fun i => f i / g i) - mean p f / mean p g =
      -covariance p (fun i => f i / g i) g / mean p g := by
  have h : (fun i => f i / g i * g i) = f := funext fun i => div_mul_cancel₀ _ (hg i)
  rw [covariance, h]
  field_simp
  ring

/-- Two equally probable outcomes for each marginal. -/
noncomputable def pairVariance (f : Bool → Bool → ℝ) (shared : Bool) : ℝ :=
  let avg := fun h : Bool → Bool → ℝ =>
    if shared then (h true true + h false false) / 2
    else (h true true + h true false + h false true + h false false) / 4
  avg (fun i j => f i j ^ 2) - avg f ^ 2

/-- Both couplings have the same marginal laws. Identical draws cancel
in a normalized weight, while opposite draws double its variance. -/
theorem sharing_both_directions :
    let w := fun i : Bool => if i then (1 : ℝ) else 2
    let f := fun i j => w i / (w i + w j)
    let g := fun i j => w i / (w i + w (!j))
    pairVariance f true = 0 ∧ pairVariance f false = 1 / 72 ∧
      pairVariance g false = 1 / 72 ∧ pairVariance g true = 1 / 36 := by
  norm_num [pairVariance]

end Hstar.Inference.Nested
