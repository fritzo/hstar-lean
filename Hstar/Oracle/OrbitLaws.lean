module

public import Hstar.Oracle.SelectorGuard
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Native order laws for the orbit benchmark

The same enumeration can be computed by searching callbacks or iterating
on boxes. Guard application and selection both reduce to composition.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation

local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)

variable (z s : Completion)

theorem orbit_transpose : orbit z s = app (app C (app V (Orbit.shift s))) z := by
  apply ext_app
  intro f
  rw [orbit, comp_apply, box_at, tran_apply]

theorem box_run (n : ℕ) : app box (run z s n) ≤ orbit z s := by
  apply le_of_app_le
  intro f
  rw [box_at, orbit_at]
  exact le_iSup (fun k => app f (run z s k)) n

theorem box_seed : app box z ≤ orbit z s := box_run z s 0

theorem box_next : app box (app s z) ≤ orbit z s := box_run z s 1

theorem orbit_closed : comp (orbit z s) (Orbit.shift s) ≤ orbit z s := by
  apply le_of_app_le
  intro f
  rw [comp_apply, orbit_at, orbit_at]
  refine iSup_le fun n => le_iSup_of_le (n + 1) ?_
  rw [Orbit.shift_at, run]

/-- A two-premise order test proves an upper bound for all finite stages. -/
theorem orbit_le {a : Completion} (h : app box z ≤ a) (hs : comp a (Orbit.shift s) ≤ a) :
    orbit z s ≤ a := by
  have le (n : ℕ) : app box (run z s n) ≤ a := by
    induction n with
    | zero => exact h
    | succ n ih =>
      apply le_of_app_le
      intro f
      have e := app_mono ih (le_refl (app (Orbit.shift s) f))
      rw [box_at, Orbit.shift_at] at e
      rw [box_at, run]
      exact e.trans ((comp_apply a _ f).ge.trans (app_mono hs le_rfl))
  apply le_of_app_le
  intro f
  rw [orbit_at]
  refine iSup_le fun i => ?_
  rw [← box_at]
  exact app_mono (le i) le_rfl

theorem orbit_iterate :
    orbit z s = app (app V (Orbit.shift (Orbit.shift s))) (app box z) := by
  have eq (a : Completion) : app (Orbit.shift (Orbit.shift s)) a = comp a (Orbit.shift s) :=
    ext_app fun f => (Orbit.shift_at _ _ _).trans (comp_apply _ _ _).symm
  refine le_antisymm (orbit_le z s (le_closure _ _) ?_) (closure_le (box_seed z s) ?_)
  · rw [← eq]
    exact map_closure_le _ _
  rw [eq]
  exact orbit_closed z s

theorem orbit_unfold :
    orbit z s = app box z ⊔ comp (orbit z s) (Orbit.shift s) := by
  refine le_antisymm (orbit_le z s le_sup_left ?_) (sup_le (box_seed z s) (orbit_closed z s))
  exact (comp_mono (sup_le (box_seed z s) (orbit_closed z s)) le_rfl).trans le_sup_right

theorem guard_comp (e : Completion) : guard e = comp (app B e) (app C S) := by
  apply ext_app
  intro f
  apply ext_app
  intro p
  rw [guard_apply, comp_apply]
  change _ = app (comp e (app (app C S) f)) p
  rw [comp_apply, tran_apply]

theorem guard_at (e f : Completion) : app (guard e) f = comp e (app (app C S) f) := by
  rw [guard_comp, comp_apply]
  rfl

theorem select_comp (e p : Completion) : select e p = comp e (app S p) := by
  apply ext_app
  intro f
  rw [select, tran_apply, guard_apply, comp_apply]

/-- Export a guarded comparison directly to the seed, on a selectable orbit. -/
theorem guard_seed {p q : Completion} (h : app (guard (orbit z s)) p ≤ app (guard (orbit z s)) q)
    (hs : Selectable (fun x => ∃ n, run z s n = x)) : app p z ≤ app q z :=
  (guard_exact (orbit_enumerates z s) hs p q).mp h z ⟨0, rfl⟩

/-- Index-free equality of the two views of the same application. -/
theorem select_constant (e : Completion) : select e (app K I) = e := by
  rw [select_comp]
  apply ext_app
  intro f
  rw [comp_apply]
  apply congrArg (app e)
  apply ext_app
  intro x
  rw [subs_apply, k_apply, identity_apply]

end Hstar.Observation.Completion.Generation
