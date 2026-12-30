module

public import Hstar.Oracle.LocalSpelling

/-! # Finite records of learned equations and entailments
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

/-- A comparison with both an algebraic and a logical spelling. -/
structure Exchange where
  left : Term
  right : Term
  source : Raw
  result : Raw

/-- These records keep finite syntax even across changes of congruence. -/
structure Log where
  equations : List (Term × Term)
  judgments : List (Raw × Raw)

def empty : Log := ⟨[],[]⟩

namespace Log

variable (l : Log) (a : Alphabet)

def addEq (x y : Term) := { l with equations := (x, y) :: l.equations }
def addFact (p q : Raw) := { l with judgments := (p, q) :: l.judgments }

def extend : Alphabet := { a with extra := fun x y => a.extra x y ∨ (x, y) ∈ l.equations }

def facts (i : Fin l.judgments.length) :
    Cell (Program (tags (l.extend a))) × Cell (Program (tags (l.extend a))) :=
  let d := l.judgments.get i
  (parse (l.extend a) d.1, parse (l.extend a) d.2)

def book : Theory (tags (l.extend a)) (4 + l.judgments.length) where
  guard := guardQ (l.extend a)
  facts := Fin.append (theory (l.extend a)).facts (l.facts a)

def Same (x y : Term) := term (l.extend a) x = term (l.extend a) y
def Has (x : Term) := Proved (l.book a) (term (l.extend a) x)
def Entails (p q : Raw) := l.Has a (push p.key q.key)

theorem entails_iff (p q : Raw) :
    l.Entails a p q ↔ Consequence (l.book a) (parse (l.extend a) p) (parse (l.extend a) q) := by
  have e : term (l.extend a) (push p.key q.key) =
      key (parse (l.extend a) p) (parse (l.extend a) q) := by
    change Board.tuple (term (l.extend a) p.key) (term (l.extend a) q.key) = _
    rw [LocalData.term,LocalData.term,Raw.key_eq,Raw.key_eq]
    rfl
  rw [Entails,Has,e]
  rfl

theorem rememberEq {x y : Term} (u : (x, y) ∈ l.equations) : l.Same a x y :=
  convert (l.extend a) (.extra (.inr u))

theorem rememberFact {p q : Raw} (u : (p, q) ∈ l.judgments) : l.Entails a p q := by
  obtain ⟨i,h⟩ := List.mem_iff_get.mp u
  rw [entails_iff]
  have m := Proved.given (t := l.book a) (Fin.natAdd 4 i)
  have eq : (l.book a).facts (Fin.natAdd 4 i) = l.facts a i :=
    Fin.append_right (theory (l.extend a)).facts (l.facts a) i
  rw [eq,facts,h] at m
  exact m

theorem base (i : Fin 4) :
    (l.book a).facts (Fin.castAdd l.judgments.length i) = (theory (l.extend a)).facts i := by
  exact Fin.append_left (theory (l.extend a)).facts (l.facts a) i

end Log
end Feedback

end Hstar.Observation.Completion.Reflection
