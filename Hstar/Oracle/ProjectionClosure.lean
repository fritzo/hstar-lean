module

public import Hstar.Oracle.ProjectionAlgebra
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure

/-! # Path closure and total induction on a retract

The corrected universal closure gives the least invariant extension
among normalized programs. For totality the nonempty path operation
has exactly the same force as a single step. These arguments do not
use a set representation of the retract.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection
local notation "V" => embed (Algebra.denote Term.closure)
local notation "BOT" => embed (⊥ : Behavior)

variable (P : Projection)

def paths (f : Completion) := app V (P.norm P f)

def positive (f : Completion) := P.through f (P.paths f)

theorem positive_at (f x : Completion) :
    app (P.norm P (P.positive f)) x =
      app (P.norm P f) (app (P.paths f) (app P.pr x)) := by
  rw [positive, norm_through_at, norm_at P P (P.paths f), norm_right]

theorem paths_extensive (f : Completion) : P.pr ≤ P.norm P (P.paths f) := by
  apply le_of_app_le
  intro x
  rw [norm_at]
  exact (P.idem x).ge.trans (app_mono le_rfl (le_closure _ _))

theorem paths_invariant (f : Completion) :
    P.norm P (P.positive f) ≤ P.norm P (P.paths f) := by
  apply le_of_app_le
  intro x
  rw [positive_at, norm_at P P (P.paths f)]
  exact (P.norm_left P f _).ge.trans (app_mono le_rfl (map_closure_le _ _))

theorem paths_least {f x y : Completion} (hx : app P.pr x ≤ app P.pr y)
    (hy : app (P.norm P f) y ≤ app P.pr y) :
    app (P.norm P (P.paths f)) x ≤ app P.pr y := by
  rw [norm_at]
  have h := closure_le hx ((P.norm_right P f y).le.trans hy)
  exact (app_mono le_rfl h).trans_eq (P.idem _)

theorem paths_fixed {f x : Completion} :
    app (P.norm P (P.paths f)) x = app P.pr x ↔ app (P.norm P f) x ≤ app P.pr x := by
  constructor
  · intro eq
    have h := app_mono (P.paths_invariant f) (le_refl x)
    rw [positive, norm_through_at, eq, norm_right] at h
    exact h
  exact fun h => le_antisymm (P.paths_least le_rfl h) (app_mono (P.paths_extensive _) le_rfl)

theorem paths_projection (f x : Completion) :
    app (P.norm P (P.paths f)) (app (P.norm P (P.paths f)) x) =
      app (P.norm P (P.paths f)) x := by
  have h := app_mono (P.paths_invariant f) (le_refl x)
  rw [positive, norm_through_at] at h
  exact ((P.paths_fixed).mpr (h.trans_eq (P.norm_left P _ _).symm)).trans
    (P.norm_left P _ _)

def saturation (f : Completion) : Projection :=
  ⟨P.norm P (P.paths f), P.paths_projection f⟩

theorem total_positive (f : Completion) : P.Total (P.positive f) ↔ P.Total f := by
  constructor
  · intro h
    apply h.down
    apply le_of_app_le
    intro x
    rw [positive_at]
    exact (P.norm_right P f x).ge.trans (app_mono le_rfl (le_closure _ _))
  intro h x hx
  rw [positive_at] at hx
  let a := P.norm P f
  let y := app (app V a) (app P.pr x)
  have pre : app a y ≤ y := map_closure_le _ _
  have post : y ≤ app a y := closure_le hx (app_mono le_rfl pre)
  exact (le_closure _ _).trans (h.bound post)

/-- Inserting the universal closure in the hypothesis proves termination
for every smaller normalized program. -/
theorem of_positive_le {f g : Completion} (hg : P.Total g)
    (h : P.norm P (P.positive f) ≤ P.norm P g) : P.Total f :=
  (P.total_positive f).mp (hg.down h)

end Hstar.Observation.Completion.Projection
