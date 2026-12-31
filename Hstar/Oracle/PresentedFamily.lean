module

public import Hstar.Oracle.ScottPresentation
import Hstar.Oracle.CompletedOrder

/-! # Uniformly presented families and a finite equation for dependent function types -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "S" => Term.s

open TraceTest (Observes)

structure Guards (X : Set Completion) (Z : Completion → Set Completion) where
  left : Term
  right : Term
  guard : ∀ x ∈ X, ∀ y, y ∈ Z x ↔ value left •ₐ x •ₐ y = value right •ₐ x •ₐ y

structure Family (X : Set Completion) (Z : Completion → Set Completion) extends Guards X Z where
  observer : Term
  observes : ∀ x ∈ X, Observes (Z x) (value observer •ₐ x)

def sections (X : Set Completion) (Z : Completion → Set Completion) :=
  {f : Completion | ∀ x ∈ X, f •ₐ x ∈ Z x}

variable {X W : Set Completion} {Z : Completion → Set Completion}

def pi (p : Presentation X) (q : Guards X Z) : Equation (sections X Z) where
  left := p.observer ◆ (S ▹ q.left)
  right := p.observer ◆ (S ▹ q.right)
  guard := by
    ext t
    change (∀ x ∈ X, t •ₐ x ∈ Z x) ↔
      value (p.observer ◆ (S ▹ q.left)) •ₐ t = value (p.observer ◆ (S ▹ q.right)) •ₐ t
    simp only [value_comp,comp_apply,p.observes.eq,value_app,vs]
    exact forall_congr' fun x => forall_congr' fun i => q.guard x i _

def constant (X : Set Completion) (p : Presentation W) : Family X (fun _ => W) where
  left := K ▹ p.left
  right := K ▹ p.right
  observer := K ▹ p.observer
  guard := by
    intro x _ y
    rw [value_app,value_app,vk,vk]
    exact p.atPoint _
  observes := by
    intro x _
    rw [value_app,vk]
    exact p.observes

end Hstar.Observation.Completion.ScottData
