module

import Hstar.HeadReadback
public import Hstar.GenericABindAdequacy
public import Hstar.GenericABindFieldModel
import Hstar.GenericABindApproximation

/-! Convergence soundness for closed SKJA programs, including nested
and higher-order uses of A. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

theorem observes_concrete {t : Expr 0} (closed : t.nameBound = 0) (h : Observes t)
    (atoms : Atom → Behavior) : t.evalClosed atoms ≠ ⊥ := by
  obtain ⟨last, head, run⟩ := h
  have ht : LiveAt t.nameBound t := LiveAt.of_bound (Nat.le_refl _)
  obtain ⟨budget, ts, _, hrun⟩ := run.realized ht (.nil _)
  change t.evalClosed (atomValue budget (ts.realize budget) (fun _ => false)) ≠ ⊥ at hrun
  have ht0 : LiveAt 0 t := LiveAt.of_bound closed.le
  have he := ht0.denote_congr_atoms (u := atomValue budget (ts.realize budget) (fun _ => false))
    (v := atoms) (fun _ ha => False.elim (Nat.not_lt_zero _ ha)) Fin.elim0
  rw [Expr.evalClosed, ← he]
  exact hrun

theorem denote_genericA (atoms : Atom → Behavior) : genericA.evalClosed atoms = aConstructor := by
  apply Observation.Behavior.ext
  intro f
  rw [Expr.evalClosed, genericA, Expr.denote_lam_apply, Expr.denote_bind]
  congr 1
  apply Observation.Behavior.ext
  intro r
  apply Observation.Behavior.ext
  intro s
  rw [Expr.denote_lam_apply, Expr.denote_lam_apply]
  simp only [Expr.denote_app, Expr.denote_var, Fin.cases_zero]
  rfl

theorem SKJA.insert_generic_closed (m : SKJA) : (m.insert genericA).nameBound = 0 := by
  induction m with
  | code => rfl
  | a => rfl
  | app _ _ hf hx => simp only [SKJA.insert, Expr.nameBound, hf, hx, Nat.max_self]

theorem SKJA.denote_insert_generic (m : SKJA) (atoms : Atom → Behavior) :
    (m.insert genericA).evalClosed atoms = ofCode (m.compile (.ofTerm .aConstructor)) := by
  induction m with
  | code => simp only [SKJA.insert, SKJA.compile, Expr.evalClosed, Expr.denote_code]
  | a => exact (denote_genericA atoms).trans (Behavior.denote_eq _)
  | app f x hf hx =>
    simp only [SKJA.insert, SKJA.compile, Expr.evalClosed, Expr.denote_app]
    change Observation.Behavior.app ((f.insert genericA).evalClosed atoms) ((x.insert genericA).evalClosed atoms) = _
    rw [hf, hx]
    rfl

/-- The generic-to-concrete half of G5 for finite structural forwarding. -/
theorem closed_adequacy_sound (m : SKJA) (h : Observes (m.insert genericA)) :
    Observation.Converges (m.compile (.ofTerm .aConstructor)) := by
  apply (converges_iff_ne_bot _).mpr
  have hb := observes_concrete m.insert_generic_closed h (fun _ => ⊥)
  rwa [SKJA.denote_insert_generic] at hb

end Hstar.GenericABind
