module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Callback
public import Hstar.Oracle.LayerScanProduct
public import Hstar.Oracle.LayerShape

/-! # Membership by order after a single constructor case split
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Generation.Layer
open Samples DataTerms
local notation "I" => embed (Algebra.denote Term.identity)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "B" => embed (Algebra.denote Term.b)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "L" => Trees.leaf
local notation "R" => embed (Algebra.denote Term.inr)
local notation "BOT" => embed (⊥ : Behavior)

/-- Membership by order alone represents every subset. -/
def Names (D : Set Completion) : Prop :=
  ∀ P : Completion → Prop, ∃ p, ∀ x ∈ D, x ≤ p ↔ P x

/-- Every test on these data can be made additive at the outermost case. -/
def Cases (D : Set Completion) := ∀ p, ∃ q, (∀ x ∈ D, app q x = app p x) ∧
  ∀ A : Set Completion, app q (⨆ x : A, x.val) = ⨆ x : A, app q x.val

variable {D E : Set Completion}

theorem Cases.names (h : Cases D) (s : Selectable D) : Names D := by
  intro P
  let A := {x ∈ D | P x}
  refine ⟨⨆ x : A, x.val,fun x hx => ⟨fun a => ?_,fun p => le_iSup_of_le ⟨x,hx,p⟩ le_rfl⟩⟩
  by_contra bad
  obtain ⟨p,y,n⟩ := s x hx
  obtain ⟨q,d,m⟩ := h p
  have v := app_mono (le_refl q) a
  rw [d x hx,y,m] at v
  apply Plotkin.idB_ne_bot
  apply embedding.injective
  refine le_antisymm (v.trans (iSup_le fun z => ?_)) (embed_bot_le _)
  rw [d _ z.property.1,n _ z.property.1 fun e => bad (e ▸ z.property.2)]
  exact le_rfl

theorem cases_sum : Cases (plus D E) := by
  intro p
  refine ⟨Trees.casesOf (comp p L) (comp p R),?_,fun A => ?_⟩
  · rintro _ (⟨x,_,rfl⟩|⟨x,_,rfl⟩)
    · rw [Trees.cases_leaf,comp_apply]
    rw [DataPrograms.cases_right,comp_apply]
  simp only [Trees.casesOf,comp_apply,box_at,iSup_app_left]

theorem cases_product : Cases (times D E) := by
  intro p
  refine ⟨app box (app Horn.curryConsumer p),?_,fun A => ?_⟩
  · rintro _ ⟨x,_,y,_,rfl⟩
    rw [box_at,pair_read,Horn.curry_at]
  simp only [box_at,iSup_app_left]

theorem names_atom {x : Completion} (a : x ≠ BOT) : Names {x} := by
  intro P
  by_cases t : P x
  · refine ⟨x,?_⟩
    rintro _ rfl
    exact iff_of_true le_rfl t
  refine ⟨BOT,?_⟩
  rintro _ rfl
  exact iff_of_false (fun l => a (le_antisymm l (embed_bot_le _))) t

theorem Names.live (h : Names D) : BOT ∉ D := by
  obtain ⟨p,e⟩ := h fun _ => False
  exact fun a => (e _ a).mp (embed_bot_le _)

theorem Shape.names (a : Shape) {f : Completion} (g : Generates a.layer f D)
    (s : Selectable D) : Names (a.layer D) ↔ BOT ∉ a.layer D := by
  refine ⟨Names.live,fun n => ?_⟩
  have h := selectable_iff_exposed.mpr ((a.regular.mono
    (selectable_iff_exposed.mp s)).trans (a.regular.lift D))
  cases a with
  | atom z => exact names_atom fun e => n e.symm
  | slot =>
    have e : D ⊆ ∅ := g.least ∅ (by simp [layer])
    exact fun _ => ⟨BOT,fun x hx => (e hx).elim⟩
  | either => exact cases_sum.names h
  | both => exact cases_product.names h

end Generation.Layer

end Hstar.Observation.Completion
