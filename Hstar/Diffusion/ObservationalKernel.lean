module

public import Hstar.ObservationCompletion
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Weighted observational kernels

Coordinates are solvability observations indexed by finite argument lists.
The square root of a weight scales each coordinate. Positive weights retain
the full observational distinction, and summable weights define a kernel.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Observation.Behavior

/-- A solvability coordinate weighted by the square root of its test weight. -/
noncomputable def weightedProbe (w : List Code → ℝ) (x : Behavior) (args : List Code) : ℝ := by
  classical
  exact if args ∈ x.traces then Real.sqrt (w args) else 0

theorem weightedProbe_injective (w : List Code → ℝ) (hw : ∀ args, 0 < w args) :
    Function.Injective (weightedProbe w) := by
  intro x y eq
  have order (a b : Behavior) (same : weightedProbe w a = weightedProbe w b) : a ≤ b := by
    apply (traces_le_iff a b).mp
    intro args ha
    by_contra hb
    have h := congrFun same args
    exact (Real.sqrt_pos.mpr (hw args)).ne' (by simpa [weightedProbe, ha, hb] using h)
  exact le_antisymm (order x y eq) (order y x eq.symm)

/-- The squared coordinate difference is the weight of a disagreement. -/
theorem weightedProbe_sub_sq (w : List Code → ℝ) (hw : ∀ args, 0 ≤ w args)
    (x y : Behavior) (args : List Code) :
    (weightedProbe w x args - weightedProbe w y args) ^ 2 =
      open scoped Classical in
      if (args ∈ x.traces ↔ args ∈ y.traces) then 0 else w args := by
  classical
  by_cases hx : args ∈ x.traces <;> by_cases hy : args ∈ y.traces <;>
    simp [weightedProbe, hx, hy, Real.sq_sqrt (hw args)]

/-- The inner product of the weighted solvability features. -/
noncomputable def observationalKernel (w : List Code → ℝ) (x y : Behavior) : ℝ :=
  ∑' args, weightedProbe w x args * weightedProbe w y args

private theorem summable_probe_product (w : List Code → ℝ) (hw : ∀ args, 0 ≤ w args)
    (hs : Summable w) (x y : Behavior) : Summable (fun args => weightedProbe w x args * weightedProbe w y args) := by
  refine Summable.of_nonneg_of_le (fun args => ?_) (fun args => ?_) hs
  · apply mul_nonneg <;> unfold weightedProbe <;> split <;> positivity
  · classical
    by_cases hx : args ∈ x.traces <;> by_cases hy : args ∈ y.traces <;>
      simp [weightedProbe, hx, hy, Real.mul_self_sqrt (hw args), hw args]

/-- Every finite quadratic form of the observational kernel is nonnegative. -/
theorem observationalKernel_posSemidef {ι : Type*} [Fintype ι] (w : List Code → ℝ)
    (hw : ∀ args, 0 ≤ w args) (hs : Summable w) (x : ι → Behavior) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * observationalKernel w (x i) (x j) := by
  let term (i j : ι) (args : List Code) := (c i * c j) * (weightedProbe w (x i) args * weightedProbe w (x j) args)
  have single (i j : ι) : Summable (term i j) :=
    (summable_probe_product w hw hs (x i) (x j)).mul_left _
  have rows (i : ι) : (∑ j, ∑' args, term i j args) = ∑' args, ∑ j, term i j args :=
    (Summable.tsum_finsetSum (fun j _ => single i j)).symm
  have total : (∑ i, ∑' args, ∑ j, term i j args) = ∑' args, ∑ i, ∑ j, term i j args := by
    symm
    apply Summable.tsum_finsetSum
    intro i _
    classical
    have addable (s : Finset ι) : Summable (fun args => ∑ j ∈ s, term i j args) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s fresh ih =>
        simp only [Finset.sum_insert fresh]
        exact (single i j).add ih
    exact addable Finset.univ
  have square (args : List Code) : (∑ i, ∑ j, term i j args) =
      (∑ i, c i * weightedProbe w (x i) args) ^ 2 := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold term
    ring
  simp only [observationalKernel, ← tsum_mul_left]
  change 0 ≤ ∑ i, ∑ j, ∑' args, term i j args
  simp only [rows, total, square]
  exact tsum_nonneg fun _ => sq_nonneg _

end Hstar.Observation.Behavior
