module

public import Hstar.Oracle.FamilyPolyMaximum
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.DiagonalBoundary
import Hstar.Oracle.ObserverLift
import Hstar.Oracle.ObserverSingleton

/-! # Polymorphic endomorphisms have no common raw lower representative -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
namespace Observer
local notation "U" => Dependent.Domain.Spell.classifier
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "L" => (Term.c ▹ Term.b)
local notation "E" => (Term.c ▹ Term.identity)
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "u" => o.post U
variable {r t v w : Term} {g a c : Ty} {x y z : A}

open Dependent.Domain (Has)

namespace Concrete
local notation "bot" => embed (⊥ : Behavior)
local notation "top" => embed (Top.top : Behavior)
local infixl:80 " ⋅ " => app
local infixr:70 " ∙ " => comp
open DataTerms (value)
local notation "J" => value Term.j

def principal := value L ∙ J

theorem principal_apply (x : Completion) :
    principal ⋅ x = app (app (embed (Algebra.denote Term.c)) (embed (Algebra.denote Term.b)))
      (J ⋅ x) := by
  rw [principal,comp_apply,DataTerms.value_app]
  rfl

theorem principal_code (x : Completion) : Dependent.Domain.Code (principal ⋅ x) := by
  rw [principal_apply]
  exact Dependent.Domain.lift_code (Dependent.Domain.join_closed _)

theorem principal_iff (x y : Completion) : Has (principal ⋅ x) y ↔ x ≤ y := by
  rw [principal_apply,Dependent.Domain.has_lift]
  change app (app (embed (Algebra.denote Term.j)) x) y = y ↔ _
  rw [j_apply,sup_eq_right]

theorem inhabit : Endo concrete (value minimum) :=
  (endo_iff (Restriction.supports false) _).mp (poly_minimum (Restriction.supports false))
    (certified_interpretation (Restriction.sound _))

theorem top_only {f : Completion} (k : Endo concrete f) :
    f ⋅ (principal ⋅ top) ⋅ top = top := by
  have a := principal_code top
  have j : concrete.post U (principal ⋅ top) = principal ⋅ top := by
    change value U ⋅ _ = _
    rw [Dependent.Domain.Spell.classifier_value,Dependent.Domain.member_U]
    exact a
  have i (y : Completion) : Restriction.At concrete (principal ⋅ top) y ↔ top ≤ y := by
    rw [← principal_iff,← show app Dependent.Domain.U (principal ⋅ top) = principal ⋅ top from
      Dependent.Domain.member_U.mpr a]
    simp only [Dependent.Domain.universal,Restriction.At,Ordered.concrete_le]
    rw [Dependent.Domain.member_U.mpr a]
    rfl
  exact le_antisymm (le_embed_top _) ((i _).mp (k _ j _ ((i _).mpr le_rfl)))

theorem lowest (x y : Completion) :
    value minimum ⋅ (principal ⋅ x) ⋅ y = x := by
  have m := certified_interpretation (Restriction.sound false)
  have k := minimum_at (Restriction.supports false) m (principal ⋅ x) y
  change _ = principal ⋅ x ⋅ value I ⋅ value BOT at k
  change value minimum ⋅ (principal ⋅ x) ⋅ y = _ at k
  rw [k,DataTerms.value_bot,principal_apply,Dependent.Domain.lift_at,comp_apply]
  change app (embed (Algebra.denote Term.identity))
    (app (app (embed (Algebra.denote Term.j)) x) bot) = _
  rw [identity_apply,j_apply,sup_eq_left.mpr (embed_bot_le _)]

theorem no_lower {f : Completion} (k : Endo concrete f) (l : f ≤ value (K ▹ I))
    (r : f ≤ value minimum) : False := by
  have z : f ∙ principal = bot := by
    apply Diagonal.crossed
    · rw [comp_apply]
      exact le_antisymm ((app_mono (app_mono r le_rfl) le_rfl).trans_eq (lowest ..)) (embed_bot_le _)
    rw [comp_apply]
    apply le_antisymm _ (embed_bot_le _)
    refine (app_mono (app_mono l le_rfl) le_rfl).trans_eq ?_
    rw [DataTerms.value_app]
    exact (congrArg (fun z => app z bot) (k_apply (value I) _)).trans (identity_apply _)
  have e : (f ∙ principal) ⋅ top ⋅ top = top := by rw [comp_apply,top_only k]
  rw [z,bot_apply,bot_apply] at e
  exact Behavior.bot_ne_top (embedding.injective e)

theorem identity : Endo concrete (value (K ▹ I)) :=
  (endo_iff (Restriction.supports false) _).mp (poly_id (Restriction.supports false) _)
    (certified_interpretation (Restriction.sound _))

theorem greatest : IsGreatest {f | Endo concrete f} (value maximum) := by
  have m := certified_interpretation (Restriction.sound false)
  have d := Restriction.supports false
  exact ⟨(endo_iff d _).mp (maximum_typed d) m,
    fun _ i => (Ordered.concrete_le ..).mp (bound d m i)⟩

theorem not_observer : ¬ ∃ r, Dependent.Domain.Code r ∧ ∀ f, Has r f ↔ Endo concrete f := by
  rintro ⟨r,h,e⟩
  have i := (e _).mpr identity
  have j := h.least (mt h.empty_iff.mp (fun n => n ⟨_,i⟩))
  exact no_lower ((e _).mp j.1) (j.2 i) (j.2 ((e _).mpr inhabit))

end Concrete
end Observer
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
