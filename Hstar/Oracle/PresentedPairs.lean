module

public import Hstar.Oracle.PresentedFamily
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder

/-! # Dependent pairs preserve both typing and comparison with three finite terms -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "S" => Term.s

open Reflection
open Formal (first second push pointwise)
open Merge (value_first value_second value_curry pair_at point_at)
open Cut.OpenModel (pair_eq)
open Shallow.Basis (hd_pair tl_pair)
open TraceTest (Observes)

def pairs (X : Set Completion) (Z : Completion → Set Completion) :=
  {t : Completion | ∃ x ∈ X, ∃ y ∈ Z x, t = pair x y}

variable {X : Set Completion} {Z : Completion → Set Completion}

def pairGate (l a b : Term) :=
  push l (push (a ◆ first) (pointwise (b ◆ first) second))

theorem gate_eq (p : Equation X) (q : Guards X Z) (t : Completion) :
    t ∈ pairs X Z ↔
    value (pairGate I p.left q.left) •ₐ t =
      value (pairGate (push first second) p.right q.right) •ₐ t := by
  simp only [pairGate,pair_at,pair_eq,point_at,value_comp,comp_apply,value_first,value_second,vi]
  constructor
  · rintro ⟨x,j,y,k,rfl⟩
    rw [hd_pair,tl_pair]
    exact ⟨rfl,(p.atPoint _).mp j,(q.guard x j _).mp k⟩
  rintro ⟨e,j,k⟩
  have v := (p.atPoint _).mpr j
  exact ⟨_,v,_,(q.guard _ v _).mpr k,e⟩

def pairEquation (p : Equation X) (q : Guards X Z) : Equation (pairs X Z) where
  left := pairGate I p.left q.left
  right := pairGate (push first second) p.right q.right
  guard := Set.ext (gate_eq p q)

def pairObserver (r t : Term) := r ◆ (S ▹ t) ◆ DataTerms.curry

theorem sees_pairs (p : Presentation X) (q : Family X Z) :
    Observes (pairs X Z) (value (pairObserver p.observer q.observer)) := by
  intro f g
  simp only [pairObserver,value_comp,value_app,value_curry,comp_apply,p.observes _ _]
  constructor
  · rintro h _ ⟨x,j,y,k,rfl⟩
    have v := h x j
    rw [vs,vs,q.observes x j _ _] at v
    simpa only [Horn.curry_at] using v y k
  intro h x j
  rw [vs,vs,q.observes x j _ _]
  intro y k
  rw [Horn.curry_at,Horn.curry_at]
  exact h _ ⟨x,j,y,k,rfl⟩

def sigma (p : Presentation X) (q : Family X Z) : Presentation (pairs X Z) where
  toEquation := pairEquation p.toEquation q.toGuards
  observer := pairObserver p.observer q.observer
  observes := sees_pairs p q

end Hstar.Observation.Completion.ScottData
