module

public import Hstar.Oracle.FeedbackRules
public import Hstar.Oracle.FeedbackImport
import Hstar.Oracle.FeedbackStrength

/-! # Three ordinary equations for the initial data judgments
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Sequent Spelling LocalData
open DataTerms (value)
open Reflection.Finite (Alphabet code Program)
open Board.Unary
open Formal (push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

namespace Feedback

namespace Formation

def test (a : Alphabet) := a.choose ◆ a.fixedTerm

/-- The three exchanges give seed membership, preservation and decoding. -/
def step (a : Alphabet) : Fin 3 → Exchange
  | 0 => .exactEq (test a ◆ seed a) (boxTerm ◆ seed a)
  | 1 => .onData a (test a ◆ a.s) (boxTerm ◆ a.s)
  | 2 => .onData a (a.k ◆ a.s) Term.inr

theorem basic (a : Alphabet) (i : Fin 3) : Basic a (step a i) := by
  match i with
  | 0 => exact .exactEq ..
  | 1 => exact .onData ..
  | 2 => exact .onData ..

/-- The identification uses only substitution into an equation. -/
theorem entries (l : Log) (a : Alphabet) (i : Fin 3) :
    (theory (l.extend a)).facts i.castSucc =
      (parse (l.extend a) (step a i).source,parse (l.extend a) (step a i).result) := by
  let b := l.extend a
  have eq (t : Term) :
      (domain b).pull (LocalData.term b t) =
        parse b (Raw.eq (test a ◆ t) (boxTerm ◆ t)) := by
    rw [domain,Cell.eq_pull]
    rfl
  match i with
  | 0 => exact congrArg (Prod.mk (parse b Raw.unit)) (eq (seed a))
  | 1 => exact congrArg (Prod.mk (domain b)) (eq a.s)
  | 2 => rfl

theorem available (l : Log) (a : Alphabet) (i : Fin 3) :
    l.Entails a (step a i).source (step a i).result := by
  rw [l.entails_iff]
  have u := l.existing a i.castSucc
  rw [entries] at u
  exact u

theorem valid {a : Alphabet} (h : a.OrbitValid) (i : Fin 3) : (step a i).Native :=
  ((basic a i).correct h).mp (correct_empty.entails h (available _ _ i))

def initial (a : Alphabet) : Log :=
  ⟨[((step a 2).left,(step a 2).right),
    ((step a 1).left,(step a 1).right),
    ((step a 0).left,(step a 0).right)],[]⟩

theorem reached (a : Alphabet) {r : Feedback.Rules}
    (w : ∀ {b}, Basic a b → r.outward b) : Reach a r (initial a) :=
  (((Reach.start (a := a) (r := r)).merge (w (basic a 0)) (available ..)).merge
    (w (basic a 1)) (available ..)).merge (w (basic a 2)) (available ..)

def Ready (a : Alphabet) (l : Log) := ∀ i, l.Same a (step a i).left (step a i).right

theorem ready (a : Alphabet) : Ready a (initial a) := by
  intro i
  apply Log.rememberEq
  match i with
  | 0 | 1 | 2 => simp [initial]

end Formation
end Feedback

end Hstar.Observation.Completion.Reflection
