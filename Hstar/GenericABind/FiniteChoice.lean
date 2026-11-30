module

public import Hstar.GenericABind.Adequacy
public import Hstar.Constants
import Mathlib.Order.BoundedOrder.Lattice

/-! A successful closed SKJA program uses only a finite join of admitted
pair callbacks. One join is substituted throughout the entire program. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code HeadExpr Probe)
open Observation.Behavior

structure PairChoice where
  retractionTerm : Term
  sectionTerm : Term
  admissible : Algebra.Admissible (Algebra.denote retractionTerm : Behavior)
    (Algebra.denote sectionTerm)

def PairChoice.term (choice : PairChoice) : Term :=
  .app (.app .pair choice.retractionTerm) choice.sectionTerm

theorem PairChoice.denote_term (choice : PairChoice) :
    (Algebra.denote choice.term : Behavior) =
      Algebra.pair (Algebra.denote choice.retractionTerm) (Algebra.denote choice.sectionTerm) := rfl

def PairChoice.joinTerm (choices : List PairChoice) : Term :=
  choices.foldr (fun p t => .app (.app .j p.term) t) .bottom

theorem PairChoice.denote_joinTerm (choices : List PairChoice) :
    (Algebra.denote (joinTerm choices) : Behavior) =
      (choices.map (Algebra.denote ∘ term)).foldr (· ⊔ ·) ⊥ := by
  induction choices with
  | nil => exact denote_bottom
  | cons p ps ih =>
    change app (app (Algebra.denote .j) (Algebra.denote p.term))
      (Algebra.denote (joinTerm ps)) = _
    rw [j_apply, ih]
    rfl

theorem PairChoice.joinTerm_append (ps qs : List PairChoice) :
    (Algebra.denote (joinTerm (ps ++ qs)) : Behavior) =
      Algebra.denote (joinTerm ps) ⊔ Algebra.denote (joinTerm qs) := by
  simp only [denote_joinTerm, List.map_append]
  induction ps with
  | nil => exact (bot_sup_eq _).symm
  | cons p ps ih =>
    simp only [List.map_cons, List.cons_append, List.foldr_cons, ih, sup_assoc]

/-- At each dynamic binder opening the concrete machine can choose any
member of the finite list. The same list is available to duplicated
and higher-order uses. -/
def FiniteChoiceDominance : Prop :=
  ∀ (m : SKJA) (ps : List PairChoice),
    Observation.Converges (m.compile (.ofTerm (PairChoice.joinTerm ps))) →
      Observes (m.insert genericA)

end Hstar.GenericABind
