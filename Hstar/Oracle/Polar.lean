module

public import Hstar.Oracle.BinaryGeneration
import Hstar.Oracle.EquationReflection
import Hstar.Oracle.InvariantData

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

abbrev hull := Generation.boxes

variable {P Q : Completion → Prop} {x y t : Completion}

theorem zero (P : Completion → Prop) (f : Completion) :
    hull P ◁ f = BOT ↔ vanish P f := by
  rw [boxes_enumerates]
  constructor
  · intro h y i
    exact le_antisymm ((le_iSup (fun z : {y // P y} => f ◁ z.val) ⟨y,i⟩).trans_eq h)
      (embed_bot_le _)
  exact fun h => le_antisymm (iSup_le fun z => (h _ z.property).le) (embed_bot_le _)

theorem extensive (h : P x) : closure P x := fun _ e => e x h

theorem names (P : Completion → Prop) (x : Completion) :
    box ◁ x ≤ hull P ↔ closure P x :=
  (hull_iff_box (boxes_enumerates P)).symm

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
