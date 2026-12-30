module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.EquationReflection
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.GuardedGeneration

/-! # One join represents the double orthogonal of every predicate
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Polar
open Generation Reflection
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local infixl:70 " ◁ " => app

def vanish (P : Completion → Prop) (f : Completion) := ∀ y, P y → f ◁ y = BOT

def closure (P : Completion → Prop) (x : Completion) :=
  ∀ f, vanish P f → f ◁ x = BOT

def hull (P : Completion → Prop) := ⨆ y : { y // P y }, box ◁ y.val

variable {P Q : Completion → Prop} {x y t : Completion}

theorem zero (P : Completion → Prop) (f : Completion) :
    hull P ◁ f = BOT ↔ vanish P f := by
  rw [hull,iSup_app_left]
  simp only [box_at]
  constructor
  · intro h y i
    exact le_antisymm ((le_iSup (fun z : {y // P y} => f ◁ z.val) ⟨y,i⟩).trans_eq h)
      (embed_bot_le _)
  exact fun h => le_antisymm (iSup_le fun z => (h _ z.property).le) (embed_bot_le _)

theorem extensive (h : P x) : closure P x := fun _ e => e x h

theorem names (P : Completion → Prop) (x : Completion) :
    box ◁ x ≤ hull P ↔ closure P x := by
  constructor
  · intro h f i
    have e := app_mono h (le_refl f)
    rw [box_at,(zero ..).mpr i] at e
    exact le_antisymm e (embed_bot_le _)
  intro h
  apply le_of_app_le
  intro f
  rw [box_at]
  by_contra n
  obtain ⟨g,i,j⟩ := (separated_iff ..).mpr n
  have a := h (comp g f) (by
    intro y hy
    rw [comp_apply]
    have b := app_mono (le_iSup (fun z : {y // P y} => box ◁ z.val) ⟨y,hy⟩) (le_refl f)
    rw [box_at] at b
    exact le_antisymm ((app_mono le_rfl b).trans_eq j) (embed_bot_le _))
  rw [comp_apply,i] at a
  exact Behavior.bot_ne_top (embedding.injective a.symm)

theorem collapse (h : ∀ f, t ◁ (f ◁ x) = t ◁ (f ◁ y)) (n : x ≠ y) :
    t ◁ TOP = t ◁ BOT := by
  by_cases l : x ≤ y
  · obtain ⟨f,i,j⟩ := (separated_iff ..).mpr (fun k => n (le_antisymm l k))
    rw [← i,← j]
    exact (h _).symm
  obtain ⟨f,i,j⟩ := (separated_iff ..).mpr l
  rw [← i,← j]
  exact h _

end Polar

end Hstar.Observation.Completion
