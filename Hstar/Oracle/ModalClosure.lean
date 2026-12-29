module

public import Hstar.Oracle.ModalOrder
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits

/-! # Transitive closure by universal closure

Apply universal closure to a normalized program. Its action on sets
selects the greatest invariant subset. Taking one additional step
preserves and reflects total induction, even for programs with failed rows.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
open Relation
local notation "V" => embed (Algebra.denote Term.closure)

def paths (f : Completion) := app V (step f)

def positive (f : Completion) := product f (paths f)

private theorem antitone_extent {p q : Completion} (h : p ≤ q) : extent q ⊆ extent p :=
  (project_order _ _).mp (app_mono le_rfl h)

theorem paths_sub (f : Completion) (X : Set ℕ) : operator (paths f) X ⊆ X := by
  have h := antitone_extent (le_closure (step f) (reprSet X))
  rw [extent_repr] at h
  exact h

theorem paths_invariant (f : Completion) (X : Set ℕ) :
    operator (paths f) X ⊆ operator f (operator (paths f) X) := by
  have h := antitone_extent (map_closure_le (step f) (reprSet X))
  rw [step_at, extent_repr] at h
  exact h

theorem paths_greatest {f : Completion} {X Y : Set ℕ} (h : Y ⊆ X) (hy : Y ⊆ operator f Y) :
    Y ⊆ operator (paths f) X := by
  have e : app (step f) (reprSet Y) ≤ reprSet Y := by
    rw [step_at, extent_repr, repr_order]
    exact hy
  have sub := antitone_extent (closure_le ((repr_order _ _).mpr h) e)
  rw [extent_repr] at sub
  exact sub

theorem positive_at (f : Completion) (X : Set ℕ) :
    operator (positive f) X = operator f (operator (paths f) X) := by
  rw [positive, operator_product]
  rfl

theorem total_positive (f : Completion) : Total (positive f) ↔ Total f := by
  constructor
  · intro h
    have le : (operator (positive f)).lfp ⊆ (operator f).lfp := by
      apply OrderHom.lfp_le
      rw [positive_at]
      exact ((operator f).mono (paths_sub _ _)).trans (operator f).map_lfp.le
    rw [show (operator (positive f)).lfp = Set.univ from h] at le
    exact Set.Subset.antisymm (Set.subset_univ _) le
  intro h
  let X := (operator (positive f)).lfp
  have e : operator f (operator (paths f) X) = X :=
    (positive_at f X).symm.trans (operator (positive f)).map_lfp
  have sub : operator f (operator (paths f) X) ⊆ operator (paths f) X :=
    paths_greatest e.le ((operator f).mono (paths_invariant f X))
  have le := ((operator f).lfp_le sub).trans (paths_sub _ _)
  rw [show (operator f).lfp = Set.univ from h] at le
  exact Set.Subset.antisymm (Set.subset_univ _) le

variable {f : Completion} {R : ℕ → ℕ → Prop}

theorem Box.paths (h : Box f R) : Box (Kernel.paths f) (ReflTransGen R) := by
  intro X i
  constructor
  · intro hi j e
    apply paths_sub f X
    induction e with
    | refl => exact hi
    | tail _ edge ih => exact (h _ _).mp (paths_invariant f X ih) _ edge
  intro hi
  let Y := {i | ∀ j, ReflTransGen R i j → j ∈ X}
  have sub : Y ⊆ X := fun i e => e i .refl
  have inv : Y ⊆ operator f Y := fun i e => (h _ _).mpr fun _ edge j path =>
    e j (path.head edge)
  exact paths_greatest sub inv hi

theorem Box.positive (h : Box f R) : Box (Kernel.positive f) (TransGen R) := by
  have a := h.mul h.paths
  intro X i
  rw [Kernel.positive, a]
  simp only [TransGen.head'_iff]

end Hstar.Observation.Completion.Kernel
