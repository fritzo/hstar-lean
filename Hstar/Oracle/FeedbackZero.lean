module

public import Hstar.Oracle.FeedbackImport
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.FeedbackRules
public import Hstar.Oracle.SequentOrder
import Hstar.Oracle.FeedbackContexts
import Hstar.Oracle.FeedbackStrength

/-! # All three imports are derivable by ordinary program equations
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

open DataTerms (value_app value_comp value_bot)

/-- These are order laws about programs in function position. -/
inductive OrderLaw : Term → Term → Prop where
  | least (x : Term) : OrderLaw (x.join .bottom) x
  | distribute (x y z : Term) : OrderLaw ((x.join y) ◆ z) ((x ◆ z).join (y ◆ z))
  | strict : OrderLaw (Term.div ◆ Term.bottom) Term.bottom

theorem join_value (x y : Term) : value (x.join y) = value x ⊔ value y := by
  rw [Term.join,value_app,value_app]
  exact j_apply _ _

theorem OrderLaw.sound {x y : Term} (h : OrderLaw x y) : value x = value y := by
  cases h with
  | least => rw [join_value,value_bot,sup_eq_left.mpr (embed_bot_le _)]
  | distribute =>
    apply ext_app
    intro t
    simp only [join_value,value_comp,comp_apply,sup_app]
  | strict =>
    apply ext_app
    intro t
    rw [value_comp,Merge.value_div,value_bot,comp_apply,bot_apply,app_embed,Behavior.div_bot]

variable {a : Alphabet} {l : Log}

def Ordered (l : Log) (a : Alphabet) :=
  ∀ {x y}, OrderLaw x y → l.Same a x y

def plus (a : Alphabet) (x y : Syntax a) : Syntax a :=
  Finite.ap (Finite.ap (LocalData.term a .j) x) y

theorem natural (o : Ordered l a) : Sequent.Logic.Pointwise (plus (l.extend a)) := by
  intro x y z
  exact Quotient.inductionOn₃ (s₁ := Finite.conversion (tags (l.extend a)))
    (s₂ := Finite.conversion (tags (l.extend a))) (s₃ := Finite.conversion (tags (l.extend a)))
    x y z fun u v w => o (.distribute u v w)

theorem Log.kernelImport (o : Ordered l a) {x y : Term}
    (h : l.Same a (y.join (Term.div ◆ x)) (Term.div ◆ x)) :
    l.Entails a (zero x) (zero y) := by
  let t := LocalData.term (l.extend a)
  have u := (l.rules a).toLogic.zero (natural o) (t .div) (t .bottom)
    (o .strict) (x := t x) (z := t y) (o (.least y)) h
  rw [l.entails_iff,zero,zero,parse_eq_eq,parse_eq_eq]
  exact u

/-- None of the three import rules is needed as a primitive. -/
theorem inward (ev : Evaluates l a) (o : Ordered l a) {b : Exchange} (d : Basic a b)
    (e : l.Same a b.left b.right) : l.Entails a b.source b.result := by
  cases d with
  | exactEq => exact Log.unconditional e
  | onData => exact Log.guardedImport ev e
  | zeros => exact Log.kernelImport o e

end Feedback

end Hstar.Observation.Completion.Reflection
