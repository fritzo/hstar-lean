module

import Hstar.Oracle.FeedbackStrength
public import Hstar.Oracle.FeedbackBook
public import Hstar.Oracle.UnaryHom
import Hstar.Oracle.UnaryHomEntries
import Hstar.Oracle.UnaryHomRules

/-! # Transport of a guarded theory through added equations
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

variable {a : Alphabet} {l m : Log}

/-- Every recorded equation is derivable in the larger quotient. -/
def Respects (a : Alphabet) (l m : Log) :=
  ∀ {x y}, (x, y) ∈ l.equations → m.Same a x y

/-- Four concrete pairs of raw queries suffice for any history. -/
def fact (a : Alphabet) : Fin 4 → Raw × Raw
  | 0 => (Raw.unit,(data a).pull (seed a))
  | 1 => (data a,(data a).pull a.s)
  | 2 => (data a,Raw.eq (a.k ◆ a.s) Term.inr)
  | 3 =>
    let q := Raw.zeros Formal.first (Term.identity ◆ Formal.second)
    let start := push (seed a) .identity
    let step := push (a.s ◆ Formal.first) Formal.second
    ((q.pull start).meet (Raw.every (data a) (q.imp (q.pull step))),Raw.every (data a) q)

theorem fact_eq (a : Alphabet) (l : Log) (i : Fin 4) :
    (theory (l.extend a)).facts i =
      (parse (l.extend a) (fact a i).1,parse (l.extend a) (fact a i).2) := by
  match i with
  | 0 | 1 | 2 | 3 => rfl

namespace Respects

variable (w : Respects a l m)
include w

theorem conversion {x y : Term} (d : Finite.Converts (tags (l.extend a)) x y) :
    Finite.Converts (tags (m.extend a)) x y := by
  induction d with
  | @extra x y e =>
    change Equation (l.extend a) x y at e
    cases e with
    | extra u =>
      cases u with
      | inl v => exact .extra (Equation.extra (.inl v))
      | inr v => exact (Finite.code_eq ..).mp (w v)
    | seed => exact .extra (Equation.seed (a := m.extend a))
    | applyConst f x => exact .extra (Equation.applyConst (a := m.extend a) f x)
    | branch x u v => exact .extra (Equation.branch (a := m.extend a) x u v)
    | unfoldFold f b x y => exact .extra (Equation.unfoldFold (a := m.extend a) f b x y)
  | base d => exact .base d
  | symm _ i => exact .symm i
  | trans _ _ i j => exact .trans i j
  | ap _ _ i j => exact .ap i j
  | under x y => exact .under x y
  | beta x => exact .beta x
  | tagSeed => exact .tagSeed
  | tagNext => exact .tagNext
  | cancel => exact .cancel
  | previous => exact .previous
  | seed f b x => exact .seed f b x
  | next f b x y => exact .next f b x y

theorem same {x y : Term} (d : l.Same a x y) : m.Same a x y :=
  (Finite.code_eq ..).mpr (w.conversion ((Finite.code_eq ..).mp d))

def hom (w : Respects a l m) : Hom (tags (l.extend a)) (tags (m.extend a)) :=
  Hom.ofEq fun _ _ e => w.same e

theorem domain : w.hom.cell (l.book a).guard = (m.book a).guard :=
  w.hom.raw (data a)

theorem mapRaw (p : Raw) : w.hom.cell (parse (l.extend a) p) = parse (m.extend a) p :=
  w.hom.raw p

theorem pushKey (p q : Raw) :
    w.hom.run (key (parse (l.extend a) p) (parse (l.extend a) q)) =
      key (parse (m.extend a) p) (parse (m.extend a) q) := by
  exact (w.hom.pairKey (parse (l.extend a) p) (parse (l.extend a) q)).trans
    (congrArg₂ key (w.mapRaw p) (w.mapRaw q))

theorem has (u : ∀ {p q}, (p, q) ∈ l.judgments → m.Entails a p q)
    {x : Term} (v : l.Has a x) : m.Has a x := by
  have step : Closed (l.book a) (fun z => Proved (m.book a) (w.hom.run z)) := by
    apply w.hom.closed (proved_closed (m.book a)) w.domain
    intro i
    induction i using Fin.addCases with
    | left i =>
      have g := m.existing a i
      rw [l.base,fact_eq]
      dsimp only
      rw [w.pushKey]
      rw [fact_eq] at g
      exact g
    | right i =>
      have e : (l.book a).facts (Fin.natAdd 4 i) = l.facts a i :=
        Fin.append_right (theory (l.extend a)).facts (l.facts a) i
      rw [e,Log.facts]
      dsimp only
      rw [w.pushKey]
      exact (m.entails_iff ..).mp (u (List.get_mem l.judgments i))
  have d := step.contains v
  rw [LocalData.term,w.hom.code] at d
  exact d

end Respects
end Feedback

end Hstar.Observation.Completion.Reflection
