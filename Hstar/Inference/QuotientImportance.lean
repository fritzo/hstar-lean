module

public import Hstar.Markov.Quotient
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite importance sampling on equivalence classes

Merging weights already drawn preserves every class statistic sample by sample.
Integrating over the proposal conditional on a class is the separate operation
that reduces variance.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Inference.QuotientImportance

open ReversibleChain (sumFiber sumFiber_mul sum_sumFiber)

variable {X B : Type*} [Fintype X]

/-- The conditional mean of a statistic given its class. Empty fibers contribute zero. -/
noncomputable def conditional (classOf : X → B) (proposal f : X → ℝ) (b : B) : ℝ :=
  sumFiber classOf (fun x => proposal x * f x) b / sumFiber classOf proposal b

private theorem proposal_fiber_pos (classOf : X → B) {proposal : X → ℝ}
    (positive : ∀ x, 0 < proposal x) (x : X) : 0 < sumFiber classOf proposal (classOf x) := by
  classical
  apply Finset.sum_pos' (fun y _ => (positive y).le)
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, positive x⟩

private theorem fiber_mul_conditional (classOf : X → B) {proposal : X → ℝ}
    (positive : ∀ x, 0 < proposal x) (f : X → ℝ) (b : B) :
    sumFiber classOf proposal b * conditional classOf proposal f b =
      sumFiber classOf (fun x => proposal x * f x) b := by
  classical
  by_cases h : ∃ x, classOf x = b
  · obtain ⟨x, rfl⟩ := h
    exact mul_div_cancel₀ _ (proposal_fiber_pos classOf positive x).ne'
  · have empty : Finset.univ.filter (fun x => classOf x = b) = ∅ := by
      ext x
      have hx : classOf x ≠ b := fun eq => h ⟨x, eq⟩
      simp [hx]
    simp [sumFiber, empty]

/-- The conditional importance ratio is the target class mass divided by the
proposal class mass, with the usual zero convention on empty classes. -/
theorem conditional_importance_weight (classOf : X → B) {proposal : X → ℝ}
    (positive : ∀ x, 0 < proposal x) (target : X → ℝ) :
    conditional classOf proposal (fun x => target x / proposal x) =
      fun b => sumFiber classOf target b / sumFiber classOf proposal b := by
  funext b
  simp [conditional, mul_div_cancel₀, fun x => (positive x).ne']

variable [Fintype B]

/-- Summing realized weights in each class leaves every class observable exactly
as it was on the original weighted sample. -/
theorem merged_sum_eq (classOf : X → B) (weights : X → ℝ) (test : B → ℝ) :
    ∑ b, sumFiber classOf weights b * test b = ∑ x, weights x * test (classOf x) :=
  sumFiber_mul classOf weights test

/-- An importance ratio multiplied by a class observable is unbiased for its
unnormalized target integral. -/
theorem importance_unbiased (classOf : X → B) {proposal : X → ℝ}
    (positive : ∀ x, 0 < proposal x) (target : X → ℝ) (test : B → ℝ) :
    let f := fun x => target x / proposal x * test (classOf x)
    (∑ x, proposal x * f x) = ∑ b, sumFiber classOf target b * test b := by
  dsimp only
  rw [sumFiber_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, mul_div_cancel₀ _ (positive x).ne']

theorem conditional_mean (classOf : X → B) {proposal : X → ℝ}
    (positive : ∀ x, 0 < proposal x) (f : X → ℝ) :
    ∑ b, sumFiber classOf proposal b * conditional classOf proposal f b = ∑ x, proposal x * f x := by
  simp only [fiber_mul_conditional classOf positive, sum_sumFiber]

/-- The variance reduction is exactly the mean squared residual. The
identity holds for any common center, in particular for the shared mean. -/
theorem variance_decomposition (classOf : X → B) {proposal : X → ℝ}
    (positive : ∀ x, 0 < proposal x) (f : X → ℝ) (center : ℝ) :
    let g := conditional classOf proposal f
    (∑ x, proposal x * (f x - center) ^ 2) =
      (∑ b, sumFiber classOf proposal b * (g b - center) ^ 2) +
        ∑ x, proposal x * (f x - g (classOf x)) ^ 2 := by
  dsimp only
  let g := conditional classOf proposal f
  change _ = (∑ b, sumFiber classOf proposal b * (g b - center) ^ 2) + _
  have orthogonal :
      ∑ x, proposal x * (f x - g (classOf x)) * (g (classOf x) - center) = 0 := by
    calc
      _ = (∑ x, proposal x * f x * (g (classOf x) - center)) -
          ∑ x, proposal x * (g (classOf x) * (g (classOf x) - center)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        rw [← sumFiber_mul classOf (fun x => proposal x * f x) (fun b => g b - center),
          ← sumFiber_mul classOf proposal (fun b => g b * (g b - center)), sub_eq_zero]
        exact Finset.sum_congr rfl fun b _ => by
          rw [← mul_assoc, fiber_mul_conditional classOf positive f b]
  rw [sumFiber_mul]
  calc
    _ = ∑ x, (proposal x * (g (classOf x) - center) ^ 2 +
        proposal x * (f x - g (classOf x)) ^ 2 +
        2 * (proposal x * (f x - g (classOf x)) * (g (classOf x) - center))) := by
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      orthogonal, mul_zero, add_zero]

/-- Strict Rao–Blackwell improvement whenever the statistic varies on a fiber
of positive proposal mass. -/
theorem variance_strict (classOf : X → B) {proposal : X → ℝ}
    (positive : ∀ x, 0 < proposal x) (f : X → ℝ) (center : ℝ)
    {x y : X} (same : classOf x = classOf y) (different : f x ≠ f y) :
    (∑ b, sumFiber classOf proposal b * (conditional classOf proposal f b - center) ^ 2) <
      ∑ z, proposal z * (f z - center) ^ 2 := by
  rw [variance_decomposition classOf positive]
  apply lt_add_of_pos_right
  apply Finset.sum_pos' (fun z _ => mul_nonneg (positive z).le (sq_nonneg _))
  have exists_residual : ∃ z, f z ≠ conditional classOf proposal f (classOf z) := by
    by_contra! eq
    exact different ((eq x).trans (same ▸ (eq y).symm))
  obtain ⟨z, hz⟩ := exists_residual
  exact ⟨z, Finset.mem_univ _, mul_pos (positive z) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))⟩

/-- For one class mass, variation of the importance ratio in that class
suffices for strict variance reduction under exact conditional averaging. -/
theorem class_mass_variance_strict [DecidableEq B] (classOf : X → B) {proposal : X → ℝ}
    (positive : ∀ x, 0 < proposal x) (target : X → ℝ) (b : B) (center : ℝ)
    {x y : X} (xclass : classOf x = b) (yclass : classOf y = b)
    (different : target x / proposal x ≠ target y / proposal y) :
    let f := fun z => if classOf z = b then target z / proposal z else 0
    (∑ a, sumFiber classOf proposal a * (conditional classOf proposal f a - center) ^ 2) <
      ∑ z, proposal z * (f z - center) ^ 2 := by
  dsimp only
  exact variance_strict classOf positive _ center (xclass.trans yclass.symm)
    (by simpa only [xclass, yclass, ite_true] using different)

variable [DecidableEq X]

/-- The deterministic strata contribute one occurrence of each pin. -/
def pinCount (pins : Finset X) (x : X) : ℝ := if x ∈ pins then 1 else 0

/-- Balance weight shared by random and deterministic occurrences of a point. -/
noncomputable def pinnedWeight (draws : ℕ) (pins : Finset X) (proposal target : X → ℝ) (x : X) : ℝ :=
  target x / ((draws : ℝ) * proposal x + pinCount pins x)

/-- The expected random contribution and the deterministic pin contribution
recover the target integral. Coverage is needed only where the target is nonzero. -/
theorem materialize_pinned_unbiased (draws : ℕ) (pins : Finset X) (proposal target : X → ℝ)
    (coverage : ∀ x, target x ≠ 0 → (draws : ℝ) * proposal x + pinCount pins x ≠ 0)
    (classOf : X → B) (test : B → ℝ) :
    let weight := pinnedWeight draws pins proposal target
    (draws : ℝ) * (∑ x, proposal x * (weight x * test (classOf x))) +
      ∑ x ∈ pins, weight x * test (classOf x) = ∑ b, sumFiber classOf target b * test b := by
  dsimp only
  have pin_sum (w : X → ℝ) : ∑ x ∈ pins, w x = ∑ x, if x ∈ pins then w x else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [sumFiber_mul, Finset.mul_sum, pin_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have pin : (if x ∈ pins then pinnedWeight draws pins proposal target x * test (classOf x) else 0) =
      pinCount pins x * (pinnedWeight draws pins proposal target x * test (classOf x)) := by
    by_cases h : x ∈ pins <;> simp [pinCount, h]
  rw [pin, ← mul_assoc (draws : ℝ), ← add_mul, pinnedWeight, ← mul_assoc]
  by_cases h : target x = 0
  · simp [h]
  · rw [mul_div_cancel₀ _ (coverage x h)]

end Hstar.Inference.QuotientImportance
