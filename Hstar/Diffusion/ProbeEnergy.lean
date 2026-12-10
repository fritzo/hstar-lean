module

public import Hstar.Diffusion.ObservationalKernel
public import Hstar.ForMathlib.MarkovQuotient

/-!
# Dirichlet energy of a solvability probe

The energy of one weighted probe is its weight times the stationary
flow through the cut defined by that observation.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.ReversibleChain

open Observation

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Full directed stationary flow across the cut defined by a single probe. -/
noncomputable def probeCrossingFlow (C : ReversibleChain α) (read : α → Behavior) (args : List Code) : ℝ := by
  classical
  exact ∑ x, ∑ y, if (args ∈ (read x).traces ↔ args ∈ (read y).traces) then 0 else C.flow x y

theorem dirichlet_weightedProbe (C : ReversibleChain α) (read : α → Behavior)
    (w : List Code → ℝ) (hw : ∀ args, 0 ≤ w args) (args : List Code) :
    C.dirichlet (fun x => (read x).weightedProbe w args) (fun x => (read x).weightedProbe w args) =
      w args * C.probeCrossingFlow read args / 2 := by
  classical
  have term (x y : α) : C.flow x y *
      (((read x).weightedProbe w args - (read y).weightedProbe w args) *
        ((read x).weightedProbe w args - (read y).weightedProbe w args)) =
      w args * (if (args ∈ (read x).traces ↔ args ∈ (read y).traces) then 0 else C.flow x y) := by
    rw [← sq, Behavior.weightedProbe_sub_sq w hw]
    split <;> simp [mul_comm]
  simp only [dirichlet, probeCrossingFlow, term, Finset.mul_sum]

/-- A semantic probe has the same energy on the quotient and on raw
terms observed through the quotient map. -/
theorem quotient_dirichlet_weightedProbe (C : ReversibleChain α) (q : α → β)
    (hq : Function.Surjective q) (read : β → Behavior) (w : List Code → ℝ)
    (hw : ∀ args, 0 ≤ w args) (args : List Code) :
    (C.quotient q hq).dirichlet (fun x => (read x).weightedProbe w args)
      (fun x => (read x).weightedProbe w args) = w args * C.probeCrossingFlow (read ∘ q) args / 2 := by
  rw [C.quotient_dirichlet]
  exact C.dirichlet_weightedProbe (read ∘ q) w hw args

/-- Twice the energy of a real observable is its directed flow-weighted
squared displacement. -/
theorem two_mul_dirichlet_eq_sum_flow_sq (C : ReversibleChain α) (f : α → ℝ) :
    2 * C.dirichlet f f = ∑ x, ∑ y, C.flow x y * (f x - f y) ^ 2 := by
  rw [dirichlet, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num)]
  simp only [sq]

/-- Pointwise uncentered second moment of one-step probe displacement,
per unit stationary mass. -/
noncomputable def probeJumpMoment (C : ReversibleChain α) (read : α → Behavior)
    (w : List Code → ℝ) (args : List Code) (x : α) : ℝ :=
  ∑ y, C.kernel x y * ((read y).weightedProbe w args - (read x).weightedProbe w args) ^ 2

theorem mean_probeJumpMoment (C : ReversibleChain α) (read : α → Behavior)
    (w : List Code → ℝ) (args : List Code) :
    C.mean (C.probeJumpMoment read w args) = 2 *
      C.dirichlet (fun x => (read x).weightedProbe w args) (fun x => (read x).weightedProbe w args) := by
  simp only [mean, probeJumpMoment, dirichlet, Finset.mul_sum, ← mul_assoc, C.mass_mul_kernel, ← sq]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end Hstar.ReversibleChain
