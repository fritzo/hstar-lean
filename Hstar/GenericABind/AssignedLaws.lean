module

import Hstar.A.BindLocalBounds
import Hstar.A.Reduction
import Hstar.Semi
public import Hstar.GenericABind.Assigned
public import Hstar.BasicTypes
import Hstar.GenericABind.AssignedOrder
public import Hstar.GenericABind.FreshSection

/-! The dynamic dominance premise transfers concrete discharge and
SEMI comparisons to full contextual comparisons of extended terms. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior

private theorem denote_semiTest (t : Expr 1) (atoms : Atom → Behavior) :
    (semiTest t).evalClosed atoms = app (app rawSemi ((Expr.lam t).evalClosed atoms)) ⊥ := by
  unfold semiTest
  rw [Expr.evalClosed, Expr.denote_bind]
  let body : Expr 2 := .app (.var 1) (.app ((.lam t : Expr 0).rename Fin.elim0)
    (.app (.var 0) (.code .bot)))
  let callback := body.lam.lam.denote atoms Fin.elim0
  let f := (Expr.lam t).evalClosed atoms
  have he (r s : Behavior) : app (app callback r) s = app r (app f (app s ⊥)) := by
    simp only [callback, Expr.denote_lam_apply, body, Expr.denote_app, Expr.denote_var,
      Expr.denote_code, Fin.cases_zero, Expr.denote_rename]
    let e : Fin 2 → Behavior := Fin.cases s (Fin.cases r (Fin.elim0 : Fin 0 → Behavior))
    have henv : (fun i : Fin 0 => e (Fin.elim0 (α := Fin 2) i)) = (Fin.elim0 : Fin 0 → Behavior) :=
      funext (fun i => Fin.elim0 i)
    rw [henv]
    change app r (t.denote atoms (Fin.cases (app s ⊥) Fin.elim0)) =
      app r (app ((Expr.lam t).denote atoms Fin.elim0) (app s ⊥))
    rw [Expr.denote_lam_apply]
  change app aConstructor callback =
    applyList (app aConstructor (Algebra.denote .semiTransport)) [f, ⊥]
  have hle (z : Behavior) :
      app aConstructor callback ≤ z ↔
        applyList (app aConstructor (Algebra.denote .semiTransport)) [f, ⊥] ≤ z := by
    rw [← show applyList (app aConstructor callback) [] = app aConstructor callback from rfl,
      aConstructor_head_le_iff, aConstructor_head_le_iff]
    simp only [applyList, he, semiTransport_apply, Behavior.comp_apply]
  exact ((hle _).mpr le_rfl).antisymm ((hle _).mp le_rfl)

theorem forwarding_context_iff_of_assigned_dominance (dom : AssignedDominance)
    {t : Expr 1} {a : Nat} (ha : t.nameBound ≤ a) :
    Less t (.var 0) ↔ ¬ ∃ last, BadForward (a + 1) (t.beta (.atom (.rigid a))) a last := by
  constructor
  · rintro h ⟨last, hb⟩
    exact hb.not_less_var ha h
  · intro h
    apply SemanticLess.less_of_assigned_dominance dom
    intro atoms hadm env
    let f := (Expr.lam t).evalClosed atoms
    have hf : f ≤ Algebra.denote .identity := by
      by_contra hbad
      have hn : (semiTest t).evalClosed atoms ≠ ⊥ := by
        rw [denote_semiTest, rawSemi_eq_semiCandidate, semiCandidate_raise hbad, top_apply]
        exact _root_.top_ne_bot
      have hlive : LiveAt a (semiTest t) := by
        have ht := LiveAt.of_bound ha
        exact .bind (.app (.var _) (.app ((LiveAt.lam ht).rename Fin.elim0)
          (.app (.var _) (.code _))))
      have hr := concrete_to_generic_of_assigned_dominance dom hlive atoms (fun i _ => hadm i) hn
      exact h ((semiTest_converges_iff t ha).mp hr)
    have he : Fin.cases (env 0) (Fin.elim0 : Fin 0 → Behavior) = env := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    have hr := app_mono hf (le_rfl : env 0 ≤ env 0)
    change app ((Expr.lam t).denote atoms Fin.elim0) (env 0) ≤ _ at hr
    rw [Expr.denote_lam_apply, Behavior.identity_apply, he] at hr
    exact hr

theorem contextual_eq_of_denote (dom : AssignedDominance) {n : Nat} {t u : Expr n}
    (h : ∀ atoms env, t.denote atoms env = u.denote atoms env) :
    Less t u ∧ Less u t :=
  ⟨SemanticLess.less_of_assigned_dominance dom (fun atoms _ env => (h atoms env).le),
    SemanticLess.less_of_assigned_dominance dom (fun atoms _ env => (h atoms env).ge)⟩

theorem semiTest_eq_rawSemi_of_assigned_dominance (dom : AssignedDominance) (t : Expr 1) :
    let u := ((Expr.code (.ofTerm .rawSemi)).app t.lam).app (.code (.ofTerm .bottom))
    Less (semiTest t) u ∧ Less u (semiTest t) := by
  dsimp only
  apply contextual_eq_of_denote dom
  intro atoms env
  have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
  subst env
  simp only [Expr.denote_app, Expr.denote_code, ← Behavior.denote_eq, denote_bottom]
  exact denote_semiTest t atoms

theorem contextual_discharge_both_of_assigned_dominance (dom : AssignedDominance)
    {n : Nat} (t : Expr n) :
    let body := t.rename (fun i => i.succ.succ)
    Less body.bind t ∧ Less t body.bind := by
  dsimp only
  apply contextual_eq_of_denote dom
  intro atoms env
  rw [Expr.denote_bind]
  apply aBind_constant
  intro r s
  rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_rename]
  rfl

theorem contextual_discharge_retraction_of_assigned_dominance (dom : AssignedDominance)
    {n : Nat} (t : Expr (n + 1)) :
    let body := t.rename (Expr.liftRen Fin.succ)
    let result := t.subst (Fin.cases (.code .top) Expr.var)
    Less body.bind result ∧ Less result body.bind := by
  dsimp only
  apply contextual_eq_of_denote dom
  intro atoms env
  let body := t.rename (Expr.liftRen Fin.succ)
  have h := aBind_unused_retraction (body.lam.lam.denote atoms env) (t.lam.denote atoms env)
    (fun r s => by
      rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_rename]
      congr 1
      funext i
      exact Fin.cases rfl (fun j => rfl) i)
  rw [Expr.denote_bind]
  change app aConstructor (body.lam.lam.denote atoms env) = _
  rw [h, Expr.denote_lam_apply, Expr.denote_subst]
  congr 1
  funext i
  exact Fin.cases (by rw [Fin.cases_zero, Fin.cases_zero, Expr.denote_code]; rfl) (fun _ => rfl) i

theorem contextual_discharge_section_of_assigned_dominance (dom : AssignedDominance)
    {n : Nat} (t : Expr (n + 1)) :
    let body := t.rename Fin.succ
    let result := t.subst (Fin.cases (.code (.ofTerm .div)) Expr.var)
    Less body.bind result ∧ Less result body.bind := by
  dsimp only
  apply contextual_eq_of_denote dom
  intro atoms env
  let body := t.rename Fin.succ
  have h := aBind_unused_section (body.lam.lam.denote atoms env) (t.lam.denote atoms env)
    (fun r s => by
      rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_rename]
      rfl)
  rw [Expr.denote_bind]
  change app aConstructor (body.lam.lam.denote atoms env) = _
  rw [h, Expr.denote_lam_apply, Expr.denote_subst]
  congr 1
  funext i
  exact Fin.cases (by rw [Fin.cases_zero, Fin.cases_zero, Expr.denote_code, ← Behavior.denote_eq]; rfl)
    (fun _ => rfl) i

end Hstar.GenericABind
