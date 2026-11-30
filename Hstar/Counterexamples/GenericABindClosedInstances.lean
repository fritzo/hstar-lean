module

public import Hstar.GenericABind.Contexts
import Hstar.GenericABind.Reducer
import Hstar.GenericABind.SectionTop
import Hstar.GenericABind.Counterexamples
import Hstar.GenericABind.RetractionOrder
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.FullAdequacy

/-! Closing substitutions do not detect capture of a forwarding field
by the lambda that will later be inspected by a live retraction. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation.Behavior

private def sectionField {n : Nat} (a : Nat) (x : Expr n) : Expr n :=
  ((Expr.atom (.sec a)).app (.code .bot)).app x

private def closedFieldTest (a : Nat) : Expr 1 :=
  (Expr.atom (.retract a)).app (sectionField a (.var 1)).lam

private theorem code_bot_eq_bottom {n : Nat} :
    Less (n := n) (.code .bot) (.code (.ofTerm .bottom)) ∧
      Less (n := n) (.code (.ofTerm .bottom)) (.code .bot) := by
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  simp only [Expr.denote_code, ← denote_eq, denote_bottom]
  rfl

private theorem eta_section_bot (a : Nat) :
    Less ((sectionField a (.var (0 : Fin 1))).lam) (sectionBot a) := by
  apply (contextual_eq_of_denote assigned_dominance ?_).1
  intro atoms env
  apply ext
  intro x
  rw [Expr.denote_lam_apply]
  rfl

private theorem closedFieldTest_bot (a : Nat) : ¬ Observes ((closedFieldTest a).beta (.code .bot)) := by
  have h : Less ((closedFieldTest a).beta (.code .bot))
      (retract a (sectionBot a)) := by
    change Less ((Expr.atom (.retract a)).app (sectionField a (.code .bot)).lam) _
    have hfield : Less (sectionField a (.code .bot)) (sectionField a (.var (0 : Fin 1))) := by
      apply (Less.refl _).app
      exact code_bot_eq_bottom.1.trans (contextual_bot_le _)
    exact (Less.refl _).app (hfield.lam.trans (eta_section_bot a))
  exact fun obs => retract_sectionBot_not_converges a _ (h.observes obs)

private theorem closedFieldTest_positive (a next : Nat) :
    Exposes next (retract a (closedFieldTest a).lam) [] (next + 2) .top := by
  apply Exposes.app
  apply Exposes.mismatch (h := Head.top.withBinder next)
  · apply Exposes.lambda
    change Exposes (next + 1) (retract a (sectionField a (.atom (.rigid next) : Expr 1)).lam)
      [] (next + 2) .top
    apply Exposes.app
    apply Exposes.forwarding (i := 0) (z := [next + 1]) (payload := .code .bot)
      (fields := [.atom (.rigid next)]) (name := next + 1)
    · exact Exposes.lambda (h := ⟨[], some (.sec a), [.code .bot, .atom (.rigid next)]⟩)
        (.app (.app (.atom (by intro i h; cases h))))
    · rfl
    · rfl
    · rfl
    · have h : ((Expr.atom (.rigid next) : Expr 0).round
          ([next + 1].filter (· != next + 1))) = .atom (.rigid next) := by
        simp [Expr.round]
      rw [h]
      exact .mismatch (.atom (by intro i h; cases h)) (Or.inl (by simp))
  · simp [Head.matches, Head.top, Head.withBinder]

/-- Every closing instance compares, but abstracting the field and
inspecting it with the same retraction separates the open terms. -/
theorem closed_instance_lemma_false (a : Nat) :
    let t : Expr 1 := (Expr.atom (.retract a)).app
      (((Expr.atom (.sec a)).app (.code .bot)).app (.var 1)).lam
    let u : Expr 1 := ((Expr.atom (.sec a)).app (.code .bot)).app (.var 0)
    (∀ σ : Fin 1 → Expr 0, Less (t.subst σ) (u.subst σ)) ∧ ¬ Less t u := by
  change (∀ σ : Fin 1 → Expr 0, Less ((closedFieldTest a).subst σ)
    ((sectionField a (.var (0 : Fin 1))).subst σ)) ∧
      ¬ Less (closedFieldTest a) (sectionField a (.var (0 : Fin 1)))
  constructor
  · intro σ
    let x := σ 0
    have hσ : σ = fun _ => x := funext (fun i => by rw [show i = 0 from Subsingleton.elim _ _])
    rw [hσ]
    change Less ((closedFieldTest a).beta x) (sectionField a x)
    by_cases obs : Observes x
    · exact (contextual_le_top _).trans (contextual_section_closed_field_top a obs)
    · have he := contextual_beta (n := 0) (closedFieldTest a) x
      have hb := contextual_beta (n := 0) (closedFieldTest a) (.code .bot)
      have hbot : Less x (.code .bot) := (contextual_le_bot_of_diverges obs).trans code_bot_eq_bottom.2
      have h : Less ((closedFieldTest a).beta x) ((closedFieldTest a).beta (.code .bot)) :=
        he.2.trans (((Less.refl _).app hbot).trans hb.1)
      exact (h.trans (contextual_le_bot_of_diverges (closedFieldTest_bot a))).trans (contextual_bot_le _)
  · intro h
    have hobs : Observes (retract a (closedFieldTest a).lam) := ⟨_, _, closedFieldTest_positive a _⟩
    have hc := ((Less.refl (.atom (.retract a))).app (h.lam.trans (eta_section_bot a))).observes hobs
    exact retract_sectionBot_not_converges a _ hc

end Hstar.GenericABind
