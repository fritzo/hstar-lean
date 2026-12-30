module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.FeedbackBook
public import Hstar.Oracle.GuardedExchange
import Hstar.Oracle.FeedbackStrength
import Hstar.Oracle.SequentOrder

/-! # Deriving guarded import from equality substitution
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Sequent Spelling LocalData
open DataTerms (value value_app value_comp)
open Reflection.Finite (Alphabet code Program)
open Board.Unary
open Formal (push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

namespace Feedback

namespace Logic
variable {U : Type} [Frame U]
local notation "B" => basis U
variable {r : Cell U → Cell U → Prop} (c : Sequent.Logic r) {d : Cell U}
include c

theorem common {w x y : U} (a : r d (Cell.eq w x)) (b : r d (Cell.eq w y)) :
    r d (Cell.eq x y) := by
  let q := Cell.eq (B).hd ((B).dot y (B).tl)
  have e (t : U) : q.pull ((B).plug t) = Cell.eq t y := by
    change (Cell.eq _ _).pull ((B).push t (B).i) = _
    rw [Cell.eq_pull,(B).hd_push,(B).assoc,(B).tl_push,(B).right]
  rw [← e]
  apply c.replaceIn (c.reverse a)
  rwa [e]

/-- A single common observer of the two outputs is enough. -/
theorem cancel {x y u v z : U}
    (atPoint : r d (Cell.eq ((B).dot u z) x))
    (atOther : r d (Cell.eq ((B).dot v z) y))
    (h : u = v) : r d (Cell.eq x y) := by
  subst v
  exact common c atPoint atOther

end Logic

def boxTerm := Term.c ▹ Term.identity

/-- These equations are parameterized only by the programs being run. -/
inductive Evaluation : Term → Term → Prop where
  | exchange (x f : Term) : Evaluation ((boxTerm ▹ x) ◆ (Term.c ▹ f)) (f ▹ x)
  | cancel (x : Term) : Evaluation ((boxTerm ▹ x) ◆ boxTerm) x

theorem Evaluation.sound {x y : Term} (m : Evaluation x y) : value x = value y := by
  have law (x f : Term) : value ((boxTerm ▹ x) ◆ (Term.c ▹ f)) = value (f ▹ x) := by
    apply ext_app
    intro t
    simp only [value_comp,value_app,comp_apply,boxTerm,
      show value .c = embed (Algebra.denote Term.c) from rfl,tran_apply,
      show value .identity = embed (Algebra.denote Term.identity) from rfl,identity_apply]
  cases m with
  | exchange x f => exact law x f
  | cancel =>
    apply (law y .identity).trans
    rw [value_app]
    exact identity_apply _

variable {a : Alphabet} {l : Log}

def Evaluates (l : Log) (a : Alphabet) :=
  ∀ {x y}, Evaluation x y → l.Same a x y

theorem enterGuard {r : Cell (Syntax (l.extend a)) → Cell (Syntax (l.extend a)) → Prop}
    (c : Logic r) (ev : Evaluates l a) {x y : Term}
    (h : l.Same a (restrict a ▹ x) (restrict a ▹ y)) :
    r (domain (l.extend a)) (Cell.eq (LocalData.term (l.extend a) x)
      (LocalData.term (l.extend a) y)) := by
  let b := l.extend a
  let t := LocalData.term b
  have point (u : Term) :
      r (domain b) (Cell.eq ((basis (Syntax b)).dot (t (restrict a ▹ u)) (t a.fixedTerm)) (t u)) := by
    have g := c.congruence (c.refl (domain b)) (t (boxTerm ▹ u))
    change r (domain b) (Cell.eq ((basis (Syntax b)).dot (t (boxTerm ▹ u))
      ((basis (Syntax b)).dot (t (Term.c ▹ restrict a)) (t a.fixedTerm)))
      ((basis (Syntax b)).dot (t (boxTerm ▹ u)) (t boxTerm))) at g
    have e : (basis (Syntax b)).dot (t (boxTerm ▹ u)) (t (Term.c ▹ restrict a)) = t (restrict a ▹ u) :=
      ev (.exchange u (restrict a))
    have k : (basis (Syntax b)).dot (t (boxTerm ▹ u)) (t boxTerm) = t u := ev (.cancel u)
    rw [← (basis (Syntax b)).assoc] at g
    rw [e,k] at g
    exact g
  exact Logic.cancel c (point x) (point y) h

theorem Log.guardedImport (ev : Evaluates l a) {x y : Term}
    (h : l.Same a (restrict a ▹ x) (restrict a ▹ y)) :
    l.Entails a (data a) (Raw.eq x y) := by
  rw [l.entails_iff,parse_eq_eq]
  exact enterGuard (l.rules a).toLogic ev h

end Feedback

end Hstar.Observation.Completion.Reflection
