module

public import Hstar.GenericABind.Assigned
import Hstar.GenericABind.Complete
import Hstar.GenericABind.ProjectionDenote
import Hstar.GenericABind.Soundness

/-! Dynamic dominance for arbitrary extended terms and adequacy for the
atom-free fragment. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior

theorem assigned_dominance : AssignedDominance := by
  intro ps next t atoms ht hadm hpos
  classical
  have repr (a : Atom) : ∃ c : Code, ofCode c = atoms a :=
    Quotient.inductionOn (atoms a) (fun c => ⟨c, rfl⟩)
  choose codes hcodes using repr
  let env : CodeAssignment := fun a => if a.index < next then codes a else .ofTerm .bottom
  have agree (a : Atom) (ha : a.index < next) : ofCode (env a) = atoms a := by
    simpa only [env, ha, ite_true] using hcodes a
  have hadm' : env.Admissible := by
    intro a
    by_cases ha : a < next
    · rw [agree (.retract a) ha, agree (.sec a) ha]
      exact hadm a ha
    · have hb (c : Atom) (hc : c.index = a) : ofCode (env c) = ⊥ := by
        simp only [env, hc, ha, ite_false]
        exact (Behavior.denote_eq .bottom).symm.trans denote_bottom
      rw [hb (.retract a) rfl, hb (.sec a) rfl]
      apply (Algebra.admissible_iff _ _).mpr
      intro x
      change app (⊥ : Behavior) (app (⊥ : Behavior) x) ≤ x
      rw [bot_apply]
      exact _root_.bot_le
  obtain ⟨p, hp⟩ := CodeProjection.exists_template ps env t
  have hvalue : ofCode (p.instantiate Fin.elim0) = t.denoteWith (PairChoice.joinValue ps) atoms Fin.elim0 := by
    have he : (fun i : Fin 0 => ofCode (Fin.elim0 i)) = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [← Observation.HeadExpr.eval_instantiate, he, hp.eval, ht.denoteWith_congr_atoms _ agree]
  have hconv := (converges_iff_ne_bot _).mpr (hvalue ▸ hpos)
  obtain ⟨pad, hpad⟩ := hconv
  obtain ⟨fuel, hw⟩ := hpad.bounded
  obtain ⟨last, h, hr, _⟩ := (replay_and_forwarding fuel).1 ps env hadm' next t _
    [] [] (List.replicate pad .top) (Nat.zero_le _) ht (.nil _) (.ofProjection hp) .nil hw
  exact ⟨last, h, hr⟩

theorem extended_adequacy {t : Expr 0} (ht : t.nameBound = 0) (atoms : Atom → Behavior) :
    Observes t ↔ t.evalClosed atoms ≠ ⊥ := by
  refine ⟨fun h => observes_concrete ht h atoms, ?_⟩
  intro h
  apply concrete_to_generic_of_assigned_dominance assigned_dominance (LiveAt.of_bound le_rfl) atoms ?_ h
  intro a ha
  rw [ht] at ha
  exact (Nat.not_lt_zero a ha).elim

end Hstar.GenericABind
