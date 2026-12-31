module

public import Hstar.Oracle.SharpIntersection
public import Hstar.Oracle.FiniteConversion

/-! # Even finite retractions can have an intersection beyond all local certificates -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery
local infixr:60 " ○ " => comp
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

open Reflection.Formal (push first pointwise)
open DataTerms (value value_comp value_app)
open ClosedLambda StreamOrder TraceTest

def checkL : Term :=
  let guard := termOf natGuard
  push (guard ◆ (Term.b ▹ termOf DiscreteTestable.nat.cast))
    (guard ◆ (Term.b ▹ termOf DiscreteTestable.nat.test))

def checkR : Term :=
  let guard := termOf natGuard
  push guard (Term.k ▹ (guard ▹ (Term.k ▹ Term.identity)))

def splitKey (t : Term) := push Term.identity t ◆ first

theorem value_left : value checkL = checkLeft := by
  simp only [checkL,push,pointwise,value_comp,value_app]
  simp only [value,denote_termOf]
  rfl

theorem value_right : value checkR = checkRight := by
  simp only [checkR,push,pointwise,value_comp,value_app]
  simp only [value,denote_termOf]
  rfl

theorem value_split (t : Term) : value (splitKey t) = graph (value t) := by
  simp only [splitKey,push,pointwise,first,value_comp,value_app]
  rfl

theorem finite_separation :
    ∃ u v : Term,
      let p := value u
      let q := value v
      p ○ p = p ∧ q ○ q = q ∧ p ○ q = p ∧ q ○ p = q ∧
      Local (Accepts (fixed p)) ∧ Local (Accepts (fixed q)) ∧
      ¬ Positive (Accepts (fixed p ∩ fixed q)) := by
  refine ⟨splitKey checkL,splitKey checkR,?_⟩
  simp only [value_split,value_left,value_right]
  exact ⟨absorb ..,absorb ..,absorb ..,absorb ..,simple (graph_test _),
    simple (graph_test _),no_intersection⟩

end Hstar.Observation.Completion.Discovery
