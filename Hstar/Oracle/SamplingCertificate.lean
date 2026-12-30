module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.SamplingSubstitution
import Hstar.Oracle.SamplingSeparation

/-! # A two-equation certificate on selectable data
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "DIV" => embed Behavior.div

local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
namespace Samples

local notation "B" => embed (Algebra.denote Term.b)
variable {D : Completion → Prop} {r u : Completion}

/-- The family of all pointwise contexts followed by r. -/
def contexts (r : Completion) := comp (app B r) S

theorem contexts_at (r h f : Completion) :
    app (app (contexts r) h) f = app r (app (app S h) f) := by
  rw [contexts,comp_apply]
  exact comp_apply ..

theorem substitution_eq (r : Completion) :
    comp (Orbit.shift r) (contexts r) = contexts r ↔ Substitution r := by
  constructor
  · intro d h f
    have e := congrArg (fun a => app (app a h) f) d
    change app (app (comp _ _) h) f = app (app (contexts r) h) f at e
    rwa [comp_apply,Orbit.shift_at,contexts_at,contexts_at] at e
  intro d
  apply ext_app
  intro h
  apply ext_app
  intro f
  rw [comp_apply,Orbit.shift_at,contexts_at,contexts_at,d]

theorem factor (c : Guards D u) (p : ∀ x, D x → Domain u x) :
    comp r u = r ↔ Supported D r := by
  constructor
  · intro e f g d
    have v := app_mono (le_refl r) ((c ..).mpr d)
    rwa [← comp_apply,← comp_apply,e] at v
  intro e
  apply ext_app
  intro f
  rw [comp_apply]
  exact le_antisymm (e _ _ fun x d => (domain_iff.mp (p x d) f).le)
    (e _ _ fun x d => (domain_iff.mp (p x d) f).ge)

theorem certificate (s : Selectable D) (c : Guards D u) (p : ∀ x, D x → Domain u x) :
    comp r u = r ∧ comp (Orbit.shift r) (contexts r) = contexts r ↔
      Supported D r ∧ Restriction r := by
  rw [factor c p,substitution_eq]
  exact and_congr_right fun d => substitution_iff s d

open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def allContexts (f : Term) := (Term.b ▹ f) ◆ Term.s

theorem program (f : Term) :
    value (shift f ◆ allContexts f) = value (allContexts f) ↔ Substitution (value f) := by
  simp only [allContexts,shift,value_comp,value_app]
  exact substitution_eq _

theorem onData {α : Type} (a : DataPrograms α) (t : DataTerms) (h : t.Spells a) (f : Term) :
    let u := shift t.test ◆ (selectorTerm ▹ t.enum)
    value (f ◆ u) = value f ∧ value (shift f ◆ allContexts f) = value (allContexts f) ↔
      Supported (Set.range a.point) (value f) ∧ Restriction (value f) := by
  dsimp only
  rw [program,value_comp]
  have e : value (shift t.test ◆ (selectorTerm ▹ t.enum)) = a.restrict := by
    simp only [shift,value_comp,value_app,h.enum,h.test]
    rfl
  rw [e,← substitution_eq]
  apply certificate a.selectable
  · intro p q
    rw [a.restrict_order]
    exact ⟨by rintro u x ⟨i,rfl⟩; exact u i,fun u i => u _ ⟨i,rfl⟩⟩
  rintro _ ⟨i,rfl⟩
  exact domain_iff.mpr fun g => a.restrict_at g i

end Samples

end Hstar.Observation.Completion
