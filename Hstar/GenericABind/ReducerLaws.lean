module

public import Hstar.A.Definable
import Hstar.GenericABind.AssignedOrder
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.ContextualLaws
import Hstar.GenericABind.FullAdequacy
public import Hstar.GenericABind.Adequacy
import Hstar.GenericABind.Soundness
public import Hstar.GenericABind.FreshSection
import Hstar.GenericABind.Counterexamples
import Hstar.GenericABind.RetractionOrder
import Hstar.A.Reduction
import Hstar.AdjointPairs

/-! Contextual equations for the validated binder rules, and a
variable-headed example whose exposed spine retains two pair names. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

theorem contextual_bind_apply {n : Nat} (body : Expr (n + 2)) (x : Expr n) :
    let inner := body.app (x.rename (fun i => i.succ.succ))
    Less (body.bind.app x) inner.bind ∧ Less inner.bind (body.bind.app x) := by
  dsimp only
  have he (atoms : Atom → Behavior) (env : Fin n → Behavior) :
      (body.bind.app x).denote atoms env =
        (body.app (x.rename (fun i => i.succ.succ))).bind.denote atoms env := by
    rw [Expr.denote_app, Expr.denote_bind, Expr.denote_bind]
    apply aBind_head
    intro r s
    rw [Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply, Expr.denote_lam_apply,
      Expr.denote_app, Expr.denote_rename]
    rfl
  exact ⟨SemanticLess.less_of_assigned_dominance assigned_dominance (fun a _ e => (he a e).le),
    SemanticLess.less_of_assigned_dominance assigned_dominance (fun a _ e => (he a e).ge)⟩

theorem contextual_bind_section_head {n : Nat} (args : List (Expr (n + 2))) :
    let t := (args.foldl Expr.app (.var 0)).bind
    Less t (.code .top) ∧ Less (.code .top) t := by
  dsimp only
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  rw [Expr.denote_bind, Expr.denote_code]
  apply aBind_top_of_instance ((args.foldl Expr.app (.var 0)).lam.lam.denote atoms env) []
    safety_generated.admissible
  rw [applyList, Expr.denote_lam_apply, Expr.denote_lam_apply]
  have htop (args : List (Expr (n + 2))) (f : Expr (n + 2))
      (hf : f.denote atoms (Fin.cases ⊤ (Fin.cases ⊥ env)) = ⊤) :
      (args.foldl Expr.app f).denote atoms (Fin.cases ⊤ (Fin.cases ⊥ env)) = ⊤ := by
    induction args generalizing f with
    | nil => exact hf
    | cons x xs ih =>
      apply ih
      rw [Expr.denote_app, hf, top_apply]
  exact htop args (.var 0) rfl

theorem contextual_bind_argument_section {n : Nat} (m : Expr (n + 3)) :
    let t := (Expr.app (.var 0) (.app (.var 1) m)).lam.bind
    let u : Expr n := (Expr.app (.var 0) (.code .top)).lam
    Less t u ∧ Less u t := by
  dsimp only
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  apply Behavior.ext
  intro y
  rw [Expr.denote_bind, Expr.denote_lam_apply, Expr.denote_app, Expr.denote_var, Expr.denote_code]
  let f := (Expr.app (.var 0) (.app (.var 1) m)).lam.lam.lam.denote atoms env
  change app (app aConstructor f) y = app y ⊤
  have he (r sec : Behavior) :
      app (app (app f r) sec) y =
        app y (app sec (m.denote atoms (Fin.cases y (Fin.cases sec (Fin.cases r env))))) := by
    simp only [f, Expr.denote_lam_apply, Expr.denote_app, Expr.denote_var, Fin.cases_zero]
    rfl
  apply le_antisymm
  · apply (aConstructor_head_le_iff f [y] _).mpr
    intro r sec _
    change app (app (app f r) sec) y ≤ _
    rw [he]
    exact app_mono le_rfl _root_.le_top
  · have hb := aBind_instance_le f [y] safety_generated.admissible
    simpa only [applyList, he, top_apply] using hb

def sharedPairCancellation : Expr 0 :=
  .bind (.app (.var 1) (.app (.var 0) (.code .bot)))

def independentPairMismatch : Expr 0 :=
  .bind (.bind (.app (.var 3) (.app (.var 0) (.code .bot))))

theorem strict_pair_sharing :
    Less sharedPairCancellation independentPairMismatch ∧
      ¬ Less independentPairMismatch sharedPairCancellation := by
  have hb : ¬ Observes sharedPairCancellation := by
    rintro ⟨last, h, hr⟩
    cases hr with
    | bind hr => exact retract_sectionBot_not_converges 0 1 ⟨last, h, hr⟩
  have ht : Observes independentPairMismatch := by
    refine ⟨2, .top, .bind (.bind (.app (.mismatch (h := ⟨[], some (.sec 1), [.code .bot]⟩) ?_ ?_)))⟩
    · exact .app (.atom (by intro i hi; cases hi))
    · intro h
      have he := h.1
      cases he
  exact ⟨(contextual_le_bot_of_diverges hb).trans (contextual_bot_le _), fun h => hb (h.observes ht)⟩

theorem SKJA.insert_contextual_eq (m : SKJA) :
    let t := m.insert genericA
    let u := Expr.code (m.compile (.ofTerm .aConstructor))
    Less t u ∧ Less u t := by
  dsimp only
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
  subst env
  rw [Expr.denote_code]
  exact m.denote_insert_generic atoms

theorem SKJA.contextual_order_iff (m n : SKJA) :
    Less (m.insert genericA) (n.insert genericA) ↔
      Observation.Less (m.compile (.ofTerm .aConstructor)) (n.compile (.ofTerm .aConstructor)) := by
  constructor
  · intro h
    exact code_order_iff.mp (m.insert_contextual_eq.2.trans (h.trans n.insert_contextual_eq.1))
  · intro h
    exact m.insert_contextual_eq.1.trans ((code_order_iff.mpr h).trans n.insert_contextual_eq.2)

def nestedHeadBody : Expr 5 :=
  (((Expr.var 4).app (.var 3)).app (.var 2)).app (.var 1) |>.app (.var 0)

def nestedPairHead : Expr 0 := .lam (.bind (.bind nestedHeadBody))

private def nestedHead (next : Nat) : Head :=
  ⟨[next], some (.rigid next), [.atom (.retract (next + 1)), .atom (.sec (next + 1)),
    .atom (.retract (next + 2)), .atom (.sec (next + 2))]⟩

private theorem nestedPairHead_exposes (next : Nat) :
    Exposes next nestedPairHead [] (next + 3) (nestedHead next) := by
  unfold nestedPairHead nestedHead
  refine Exposes.lambda (h := ⟨[], some (.rigid next), _⟩) ?_
  apply Exposes.bind
  apply Exposes.bind
  exact .app (.app (.app (.app (.atom (by intro i hi; cases hi)))))

private theorem nestedPairHead_unique {next last : Nat} {h : Head}
    (run : Exposes next nestedPairHead [] last h) : h = nestedHead next := by
  unfold nestedPairHead at run
  cases run with
  | lambda run =>
    change Exposes (next + 1) (.bind _) [] last _ at run
    cases run with
    | bind run =>
      change Exposes (next + 2) (.bind _) [] last _ at run
      cases run with
      | bind run =>
        change Exposes (next + 3)
          (((((Expr.atom (.rigid next)).app (.atom (.retract (next + 1)))).app
            (.atom (.sec (next + 1)))).app (.atom (.retract (next + 2)))).app
              (.atom (.sec (next + 2)))) [] last _ at run
        cases run with
        | app run =>
          cases run with
          | app run =>
            cases run with
            | app run =>
              cases run with
              | app run =>
                cases run
                rfl

/-- The literal single-binder head grammar cannot record this successful
exposure. Both fresh pair names occur in the variable's pending spine. -/
theorem single_pair_head_grammar_false :
    Observes nestedPairHead ∧
      ∀ last h, Exposes 0 nestedPairHead [] last h →
        ¬ ∃ a : Nat, ∀ b : Nat, b ≠ a → ∀ x ∈ h.args, x.avoidsPair b := by
  refine ⟨⟨3, _, nestedPairHead_exposes 0⟩, ?_⟩
  intro last h run
  rw [nestedPairHead_unique run]
  rintro ⟨a, ha⟩
  by_cases he : a = 1
  · subst a
    have hn := ha 2 (by decide) (.atom (.retract 2)) (by simp [nestedHead])
    exact hn rfl
  · have hn := ha 1 (Ne.symm he) (.atom (.retract 1)) (by simp [nestedHead])
    exact hn rfl

end Hstar.GenericABind
