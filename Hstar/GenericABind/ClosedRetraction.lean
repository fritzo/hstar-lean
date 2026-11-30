module

import Hstar.GenericABind.ContextualLaws
import Hstar.GenericABind.RetractionOrder
import Hstar.GenericABind.Relabel
import Hstar.GenericABind.FullAdequacy
import Hstar.GenericABind.AssignedLaws
import Hstar.Div
public import Hstar.GenericABind.Denote

/-! Retraction of a closed operand without free names, and rewriting under a pair binder. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior

def Expr.divApply {n : Nat} (m : Expr n) : Expr n := .app (.code (.ofTerm .div)) m

theorem Expr.denote_divApply {n : Nat} (m : Expr n) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) :
    m.divApply.denote atoms env = Behavior.app div (m.denote atoms env) := by
  rw [divApply, denote_app, denote_code, ← Behavior.denote_eq, denote_div]

/-- A live retraction agrees with DIV on an operand with no free indices or names.
The operand may have pair binders of its own. -/
theorem contextual_retract_closed (a : Nat) (m : Expr 0) (hm : m.nameBound = 0) :
    Less (.app (.atom (.retract a)) m) m.divApply ∧
      Less m.divApply (.app (.atom (.retract a)) m) := by
  let r : Expr 0 := .atom (.retract a)
  by_cases hc : Observes m
  · obtain ⟨last, head, run⟩ := converges_rebase (start := a + 1) (LiveAt.of_bound le_rfl)
      (LiveAt.of_bound (hm.trans_le (Nat.zero_le _))) hc
    have hr := top_le_of_exposes (LiveAt.app (LiveAt.atom (.retract a) (Nat.lt_succ_self a))
      (LiveAt.of_bound (hm.trans_le (Nat.zero_le _))))
      (.app (.mismatch run (run.not_matches_of_fresh_pair
        (LiveAt.of_bound (hm.trans_le (Nat.zero_le _))) (Nat.lt_succ_self a))))
    have hd : Less m.divApply (.code .top) ∧ Less (.code .top) m.divApply := by
      apply contextual_eq_of_denote assigned_dominance
      intro atoms env
      have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
      subst env
      rw [Expr.denote_divApply, Expr.denote_code]
      rcases div_range (m.evalClosed atoms) with hb | ht
      · exact ((extended_adequacy hm atoms).mp hc
          ((le_div (m.evalClosed atoms)).trans_eq hb |>.antisymm _root_.bot_le)).elim
      · exact ht
    exact ⟨(contextual_le_top (r.app m)).trans hd.2, hd.1.trans hr⟩
  · let bot : Expr 0 := .code (.ofTerm .bottom)
    have hb := contextual_le_bot_of_diverges hc
    have hr := contextual_retraction_bottom (n := 0) a
    have hd : Less m.divApply bot ∧ Less bot m.divApply := by
      apply contextual_eq_of_denote assigned_dominance
      intro atoms env
      have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
      subst env
      have hz : m.evalClosed atoms = ⊥ := Classical.not_not.mp
        (fun hn => hc ((extended_adequacy hm atoms).mpr hn))
      rw [Expr.denote_divApply, Expr.denote_code, ← Behavior.denote_eq, denote_bottom]
      change Behavior.app div (m.evalClosed atoms) = ⊥
      rw [hz, div_bot]
    exact ⟨((Less.refl r).app hb).trans (hr.1.trans hd.2),
      hd.1.trans (hr.2.trans ((Less.refl r).app (contextual_bot_le m)))⟩

end Hstar.GenericABind
