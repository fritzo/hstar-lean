module

public import Hstar.Oracle.SetComparison
public import Hstar.Oracle.EquationReflection
public import Hstar.Oracle.ChurchSearch
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.GuardedGeneration

/-! # Checking least fixed points of programs on sets

Normalize the argument before applying an arbitrary program. This gives a
monotone operator on sets. One order premise and one exclusion judgment
check its least fixed point, without a fixed point combinator for sets.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
open Reflection
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "B" => embed (Algebra.denote Term.b)

/-- The representation and the reading both reverse order. -/
def operator (f : Completion) : Set ℕ →o Set ℕ where
  toFun X := extent (app f (reprSet X))
  monotone' := by
    intro X Z h
    exact (project_order _ _).mp (app_mono le_rfl (app_mono le_rfl ((repr_order _ _).mpr h)))

theorem operator_at (f p : Completion) :
    operator f (extent p) = extent (app f (app project p)) := by
  change extent (app f (reprSet (extent p))) = _
  rw [repr_extent]

/-- The fixed comparison on the right of the premise. -/
def step (f : Completion) := comp project (comp f project)

theorem closed_iff (f p : Completion) :
    app project p ≤ app (step f) p ↔ operator f (extent p) ⊆ extent p := by
  rw [step, comp_apply, comp_apply, project_order, operator_at]

/-- No closed set omits a member of the indicated set. -/
def inductionTest (f p : Completion) :=
  counterexample project (step f) project (app K (app project p))

theorem induction_iff (f p : Completion) :
    NoRoot (inductionTest f p) ↔ extent p ⊆ (operator f).lfp := by
  rw [inductionTest, ← entails_iff]
  simp only [Entails, closed_iff, k_apply, project_order]
  constructor
  · intro h
    have inc := h (reprSet (operator f).lfp)
    rw [extent_repr] at inc
    exact inc (operator f).map_lfp.le
  intro h x hx
  exact h.trans ((operator f).lfp_le hx)

theorem least_iff (f p : Completion) :
    extent p = (operator f).lfp ↔
      app project p ≤ app (step f) p ∧ NoRoot (inductionTest f p) := by
  rw [closed_iff, induction_iff]
  constructor
  · intro h
    rw [h]
    exact ⟨(operator f).map_lfp.le, Set.Subset.rfl⟩
  exact fun ⟨a,b⟩ => b.antisymm ((operator f).lfp_le a)

/-- The usual least fixed point on programs computes the greatest fixed
point on sets, because the zero-set reading reverses order. -/
def greatest := comp Y (comp (app B project) (Orbit.shift project))

theorem greatest_at (f : Completion) : app greatest f = reprSet (operator f).gfp := by
  have eq : app greatest f = app Y (step f) := by
    rw [greatest, comp_apply, comp_apply, Orbit.shift, tran_apply]
    rfl
  rw [eq]
  have fixed : app Y (step f) = app (step f) (app Y (step f)) := by
    generalize step f = u
    approximate_completion
    simp only [Behavior.leastFixedPoint_apply]
    exact Behavior.fixed_unfold _
  have act (p : Completion) : app (step f) p = reprSet (operator f (extent p)) := by
    rw [step, comp_apply, comp_apply, operator_at, repr_extent]
  apply le_antisymm
  · apply Y_le
    rw [act, extent_repr, (operator f).map_gfp]
  have e := fixed.trans (act _)
  have h := congrArg extent e
  rw [extent_repr] at h
  exact ((repr_order _ _).mpr ((operator f).le_gfp h.le)).trans_eq
    ((congrArg reprSet h).trans e.symm)

/-- A completed name exists for every operator. -/
theorem least_exists (f : Completion) :
    ∃ p, app project p ≤ app (step f) p ∧ NoRoot (inductionTest f p) :=
  ⟨reprSet (operator f).lfp, (least_iff _ _).mp (extent_repr _)⟩

/-- Which monotone operators are obtained directly from programs?
Every output row must either fail or demand a fixed set of inputs. -/
theorem operator_iff (F : Set ℕ →o Set ℕ) :
    (∃ f, operator f = F) ↔ ∀ n, Row (fun X => n ∈ F X) := by
  constructor
  · rintro ⟨f,rfl⟩ n
    have h := row_test (comp (app Generation.box (embed (PartrecCompiler.num n))) f)
    simp only [comp_apply, Generation.box_at] at h
    exact h
  intro h
  choose g hg using fun n => (h n).test
  refine ⟨pack g, ?_⟩
  ext X n
  change app (app (pack g) (reprSet X)) (embed (PartrecCompiler.num n)) = BOT ↔ _
  rw [pack_at]
  exact hg _ _

end Hstar.Observation.Completion.Kernel
