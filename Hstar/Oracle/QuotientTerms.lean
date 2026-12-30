module

public import Hstar.Oracle.QuotientPrograms
public import Hstar.Oracle.DataTerms

/-! # Finite programs for a quotient and its presentation map
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataTerms
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Generation DataPrograms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def collapse (a : DataTerms) (e : Term) := Term.c ▹ (shift e ◆ (selectorTerm ▹ a.enum))

def quotient (a : DataTerms) (e : Term) :=
  DataTerms.mk (a.enum ◆ shift (a.collapse e)) (shift (shift a.test))

variable {α β : Type} {A : DataPrograms α} {q : α → β} {a : DataTerms}

theorem Spells.collapse (h : a.Spells A) (e : Term) :
    value (a.collapse e) = A.collapse (value e) := by
  simp only [DataTerms.collapse,shift,value_app,value_comp,h.enum]
  rfl

theorem Spells.quotient (h : a.Spells A) {e : Term} {p : Completion}
    (k : value e = p) (t : A.Identifies q p) (s : Function.Surjective q) :
    (a.quotient e).Spells (t.quotient s) := by
  constructor
  · simp only [DataTerms.quotient,shift,value_app,value_comp,h.enum,h.collapse,k]
    rfl
  simp only [DataTerms.quotient,shift,value_app,h.test]
  rfl

end Hstar.Observation.Completion.DataTerms
