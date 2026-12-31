module

public import Hstar.Oracle.ForcedPoints
public import Hstar.Oracle.RelabelRestriction
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A single inequality for the observable closure of a domain -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
open DataTerms (value value_app)

open TraceTest (Observes pre)
variable {X Z : Set Completion} {x r s u : Completion}

theorem principal (h : Observes X r) :
    x ∈ hull X ↔ ∀ p, r •ₐ p ≤ r •ₐ annihilator x → p ≤ annihilator x := by
  constructor
  · intro k p t
    have w := k p (annihilator x) ((h _ _).mp t)
    rw [annihilator_apply_of_le le_rfl] at w
    exact le_annihilator_iff.mpr (le_antisymm w (embed_bot_le _))
  intro k
  apply forced_iff.mpr
  intro p live
  by_contra! v
  refine live (le_annihilator_iff.mp (k p ((h ..).mpr ?_)))
  intro y i
  by_cases z : y ≤ x
  · rw [v y i z]
    exact embed_bot_le _
  rw [annihilator_apply_of_not_le z]
  exact le_embed_top _

theorem polar (h : Observes X r) :
    x ∈ hull X ↔ annihilator (annihilator x) ≤ annihilator (r •ₐ annihilator x) ○ r := by
  rw [principal h]
  constructor
  · intro k
    apply le_of_app_le
    intro p
    rw [comp_apply]
    by_cases z : r •ₐ p ≤ r •ₐ annihilator x
    · rw [annihilator_apply_of_le (k p z)]
      exact embed_bot_le _
    rw [annihilator_apply_of_not_le z]
    exact le_embed_top _
  intro i p j
  have v := app_mono i (le_refl p)
  rw [comp_apply,annihilator_apply_of_le j] at v
  exact annihilator_apply_eq_bot.mp (le_antisymm v (embed_bot_le _))

def Preserves (r s u : Completion) :=
  ∀ f g, s •ₐ f ≤ s •ₐ g → r •ₐ (u •ₐ f) ≤ r •ₐ (u •ₐ g)

theorem domain_iff (h : Observes X r) (k : Observes Z s) (w : NaturalOn r u) :
    Preserves r s u ↔ Set.MapsTo (app (u •ₐ I)) X (hull Z) := by
  constructor
  · intro l x j f g v
    have a := (h _ _).mp (l f g ((k ..).mpr v)) x j
    rwa [(character h).mp w x j f,(character h).mp w x j g] at a
  intro l f g v
  apply (h ..).mpr
  intro x j
  rw [(character h).mp w x j f,(character h).mp w x j g]
  exact (l j) f g ((k ..).mp v)

theorem guarded (a b : Completion) : hull (Equalizer a b) = Equalizer a b :=
  Set.Subset.antisymm (fun _ i => equalities.mp i a b (fun _ j => j)) fun _ => contains

end Hstar.Observation.Completion.Relabel
