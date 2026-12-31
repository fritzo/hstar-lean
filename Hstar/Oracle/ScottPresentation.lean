module

public import Hstar.Oracle.ScottListObserver
public import Hstar.Oracle.ScottListArrow

/-! # A finite membership equation and an optional observer for a collection of programs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "B" => Term.b

open Relabel (Equalizer)
open TraceTest (Observes)

structure Equation (X : Set Completion) where
  left : Term
  right : Term
  guard : X = Equalizer (value left) (value right)

structure Presentation (X : Set Completion) extends Equation X where
  observer : Term
  observes : Observes X (value observer)

variable {X Z : Set Completion}

theorem Equation.atPoint (p : Equation X) (x : Completion) :
    x ∈ X ↔ value p.left •ₐ x = value p.right •ₐ x := Set.ext_iff.mp p.guard x

def singleton (a : Term) : Presentation {value a} where
  left := I
  right := K ▹ a
  observer := eval a
  guard := by ext; simp only [Equalizer,Set.mem_ofPred_eq,Set.mem_singleton_iff,value_app,vk,vi]
  observes := by intro f g; simp only [eval_at,Set.forall_mem_singleton]

def Equation.list (e : Equation X) : Equation (lists X) where
  left := validate e.left
  right := target e.right
  guard := by
    have k := membership e.left e.right
    rwa [← e.guard] at k

def Presentation.list (p : Presentation X) : Presentation (lists X) where
  toEquation := p.toEquation.list
  observer := all p.observer
  observes := observes_lists p.observes

def Presentation.arrow (p : Presentation X) (e : Equation Z) : Equation (maps X Z) where
  left := p.observer ◆ (B ▹ e.left)
  right := p.observer ◆ (B ▹ e.right)
  guard := by
    have k := arrow_eq p.observes e.left e.right
    rwa [← e.guard] at k

def unit := singleton I
def lengths := lists {value I}
def numbers : Presentation lengths := unit.list

end Hstar.Observation.Completion.ScottData
