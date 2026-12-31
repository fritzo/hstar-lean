module

public import Hstar.Oracle.PresentedFamily
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.MergeSwitch

/-! # Compile a varying function type and compare sections on their legal arguments -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "B" => Term.b
local notation "S" => Term.s

open Reflection.Formal (pointwise)
open Reflection.Merge (point_at)

def familyMaps (Y₁ Y₂ : Completion → Set Completion) (x : Completion) := maps (Y₁ x) (Y₂ x)
def gate (r f : Term) := pointwise (B ◆ r) (B ◆ f)

variable {X : Set Completion} {Y₁ Y₂ : Completion → Set Completion}

def familyArrow (p : Family X Y₁) (q : Guards X Y₂) : Guards X (familyMaps Y₁ Y₂) where
  left := gate p.observer q.left
  right := gate p.observer q.right
  guard := by
    intro x j f
    simp only [gate,point_at,value_comp,comp_apply,vb,(p.observes x j).eq]
    change (∀ y ∈ Y₁ x, f •ₐ y ∈ Y₂ x) ↔ _
    exact forall_congr' fun y => forall_congr' fun _ => q.guard x j _

def nested (r t : Term) := r ◆ (S ▹ t)

theorem nested_le (p : Presentation X) (q : Family X Y₁) (f g : Completion) :
    value (nested p.observer q.observer) •ₐ f ≤ value (nested p.observer q.observer) •ₐ g ↔
      ∀ x ∈ X, ∀ y ∈ Y₁ x, f •ₐ x •ₐ y ≤ g •ₐ x •ₐ y := by
  simp only [nested,value_comp,comp_apply,value_app,p.observes _ _,vs]
  exact forall_congr' fun x => forall_congr' fun j => q.observes x j _ _

theorem nested_eq (p : Presentation X) (q : Family X Y₁) (f g : Completion) :
    value (nested p.observer q.observer) •ₐ f = value (nested p.observer q.observer) •ₐ g ↔
      ∀ x ∈ X, ∀ y ∈ Y₁ x, f •ₐ x •ₐ y = g •ₐ x •ₐ y := by
  simp only [le_antisymm_iff,nested_le p q,forall_and]

end Hstar.Observation.Completion.ScottData
