module

import Hstar.GenericABindApproximation
import Hstar.BohmStrictness
import Hstar.GenericABindAssignedOrder
import Hstar.GenericABindFullAdequacy
public import Hstar.GenericABindFreshSection
import Hstar.GenericABindRelabel
public import Hstar.Constants
import Hstar.GenericABindContextualLaws

/-! Contextual top and bottom from the head machine, and the resulting
extreme cases of the live retraction's infimum property. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior
open ABindFieldBoxes

theorem contextual_le_top {n : Nat} (t : Expr n) : Less t (.code .top) := by
  apply SemanticLess.less_of_assigned_dominance assigned_dominance
  intro atoms _ env
  rw [Expr.denote_code]
  exact _root_.le_top

theorem contextual_bot_le {n : Nat} (t : Expr n) : Less (.code (.ofTerm .bottom)) t := by
  apply SemanticLess.less_of_assigned_dominance assigned_dominance
  intro atoms _ env
  rw [Expr.denote_code, ← Behavior.denote_eq, denote_bottom]
  exact _root_.bot_le

theorem top_le_of_exposes {next last : Nat} {t : Expr 0}
    (ht : LiveAt next t) (run : Exposes next t [] last .top) : Less (.code .top) t := by
  rintro c ⟨l, h, obs⟩
  obtain ⟨b₁, plan₁⟩ := run.field_plan (fun _ _ h => pair_le_aConstructor h) ht (.nil _)
  obtain ⟨b₂, plan₂⟩ := obs.field_plan (fun _ _ h => pair_le_aConstructor h) (LiveAt.of_bound le_rfl) (.nil _)
  let b := max b₁ (max b₂ (max h.binders.length h.args.length))
  let v : Nat → Bool := fun _ => false
  obtain ⟨ts, hs, rt⟩ := plan₁ b (Nat.le_max_left _ _) v
  obtain ⟨us, hu, ru⟩ := plan₂ b ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)) v
  let r := (ts ++ us).realize b
  have hfit := Tests.realize_fits ((hs.append hu).safe)
  have ht' : exprValue aConstructor b r v t = ⊤ := by
    have he := rt r hfit.left []
    change (⊤ : Behavior) ≤ exprValue aConstructor b r v t at he
    exact _root_.le_top.antisymm he
  have hnonzero : exprValue aConstructor b r v (c.fill (.code .top)) ≠ ⊥ := by
    have hscope := obs.live (LiveAt.of_bound le_rfl) (.nil _)
    let initial := h.binders.map (rigidValue b v)
    have hne : ¬ h.aligned (.sec l) := by
      intro ha
      exact (Nat.lt_irrefl l) (hscope.atom (.sec l) ha.1)
    obtain ⟨probe, _, _, htop⟩ := mismatch_probe b (.sec l) h initial (List.length_map _)
      (by dsimp [b]; omega) (by dsimp [b]; omega) hne hscope.bareRetract
    have hh := ru r hfit.right (probe.drop initial.length)
    rw [htop us r v _ hfit.right (List.length_map _)] at hh
    intro hz
    simp only [List.map_nil, List.nil_append, hz, applyList_bot] at hh
    exact not_le_of_gt bot_lt_top hh
  let atoms := atomValue b r v
  have hc : (c.fill (.code .top)).evalClosed atoms ≤ (c.fill t).evalClosed atoms := by
    apply c.denote_fill_mono atoms _ Fin.elim0
    intro env
    have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst env
    rw [Expr.denote_code]
    exact ht'.ge
  apply concrete_to_generic_of_assigned_dominance assigned_dominance (LiveAt.of_bound le_rfl) atoms
    (fun a _ => (Tests.realize_exact ((hs.append hu).safe) a).le)
  intro hz
  exact hnonzero ((hc.trans_eq hz).antisymm _root_.bot_le)

theorem contextual_le_bot_of_diverges {t : Expr 0} (h : ¬ Observes t) :
    Less t (.code (.ofTerm .bottom)) := by
  apply SemanticLess.less_of_assigned_dominance assigned_dominance
  intro atoms hadm env
  have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
  subst env
  rw [Expr.denote_code, ← Behavior.denote_eq, denote_bottom]
  by_contra hn
  exact h (concrete_to_generic_of_assigned_dominance assigned_dominance (LiveAt.of_bound le_rfl)
    atoms (fun a _ => hadm a) (fun hz => hn hz.le))

theorem contextual_cross_section {a b : Nat} (hne : a ≠ b) (x : Expr 0) :
    let t := Expr.app (.atom (.retract a)) (.app (.atom (.sec b)) x)
    Less t (.code .top) ∧ Less (.code .top) t := by
  dsimp only
  refine ⟨contextual_le_top _, ?_⟩
  apply top_le_of_exposes (next := ((Expr.atom (.retract a)).app ((Expr.atom (.sec b)).app x)).nameBound)
    (LiveAt.of_bound le_rfl)
  apply Exposes.app
  apply Exposes.mismatch
  · exact .app (.atom (by intro _ hh; cases hh))
  · intro h
    exact hne (Atom.sec.inj (Option.some.inj h.1.symm))

theorem contextual_retraction_join {n : Nat} (a : Nat) (x y : Expr n) :
    let r : Expr n := .atom (.retract a)
    Less (r.app (x.join y)) ((r.app x).join (r.app y)) ∧
      Less ((r.app x).join (r.app y)) (r.app (x.join y)) := by
  dsimp only
  have he (budget : Nat) (ts : Tests) (hs : ts.Safe budget) (env : Fin n → Behavior) :
      let atoms := atomValue budget (ts.realize budget) (fun _ => false)
      ((Expr.atom (.retract a)).app (x.join y)).denote atoms env =
        (((Expr.atom (.retract a)).app x).join ((Expr.atom (.retract a)).app y)).denote atoms env := by
    dsimp only
    simp only [Expr.denote_app, Expr.denote_join, Expr.denote_atom]
    exact ts.realize_preservesJoin hs a _ _
  exact ⟨less_of_realized_assignments assigned_dominance (fun b t h e => (he b t h e).le),
    less_of_realized_assignments assigned_dominance (fun b t h e => (he b t h e).ge)⟩

def RetractionInfimum (a : Nat) (m : Expr 0) : Prop :=
  (∀ x : Expr 0, Less m ((Expr.atom (.sec a)).app x) → Less ((Expr.atom (.retract a)).app m) x) ∧
    ∀ y : Expr 0, (∀ x : Expr 0, Less m ((Expr.atom (.sec a)).app x) → Less y x) →
      Less y ((Expr.atom (.retract a)).app m)

theorem retractionInfimum_of_top {a : Nat} {m : Expr 0}
    (h : Less (.code .top) ((Expr.atom (.retract a)).app m)) : RetractionInfimum a m :=
  ⟨fun _ hx => contextual_retraction_lower_bound hx, fun y _ => (contextual_le_top y).trans h⟩

theorem retractionInfimum_of_diverges {a : Nat} {m : Expr 0}
    (h : ¬ Observes m) : RetractionInfimum a m := by
  refine ⟨fun _ hx => contextual_retraction_lower_bound hx, ?_⟩
  intro y hy
  exact (hy _ ((contextual_le_bot_of_diverges h).trans (contextual_bot_le _))).trans (contextual_bot_le _)

theorem retractionInfimum_of_unit {a : Nat} {m : Expr 0}
    (h : Less m ((Expr.atom (.sec a)).app ((Expr.atom (.retract a)).app m))) : RetractionInfimum a m :=
  ⟨fun _ hx => contextual_retraction_lower_bound hx, fun _ hy => hy _ h⟩

theorem semiTest_contextual_cases {t : Expr 1} {a : Nat} (ha : t.nameBound ≤ a) :
    (Less t (.var 0) → Less (semiTest t) (.code (.ofTerm .bottom)) ∧
      Less (.code (.ofTerm .bottom)) (semiTest t)) ∧
    (¬ Less t (.var 0) → Less (semiTest t) (.code .top) ∧ Less (.code .top) (semiTest t)) := by
  have hlive : LiveAt a (semiTest t) :=
    .bind (.app (.var _) (.app ((LiveAt.lam (LiveAt.of_bound ha)).rename Fin.elim0)
      (.app (.var _) (.code _))))
  constructor
  · intro h
    refine ⟨contextual_le_bot_of_diverges ?_, contextual_bot_le _⟩
    intro hr
    exact (forwarding_context_iff ha).mp h
      ((semiTest_converges_iff t ha).mp (converges_rebase (LiveAt.of_bound le_rfl) hlive hr))
  · intro h
    have hbad : ∃ last, BadForward (a + 1) (t.beta (.atom (.rigid a))) a last := by
      by_contra hn
      exact h ((forwarding_context_iff ha).mpr hn)
    obtain ⟨last, hb⟩ := hbad
    exact ⟨contextual_le_top _, top_le_of_exposes hlive (hb.semiTest_exposes_top ha)⟩

end Hstar.GenericABind
