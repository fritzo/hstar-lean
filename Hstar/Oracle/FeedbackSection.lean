module

public import Hstar.Oracle.FeedbackScope
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.KernelOrder
public import Hstar.Oracle.FeedbackReduction

/-! # Conversion assumptions for a single export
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

open Samples Generation
open DataTerms (value_app value_comp)

inductive SectionLaw (a : Alphabet) : Term → Term → Prop where
  | commute (p q : Term) : SectionLaw a (p.join q) (q.join p)
  | over (p : Term) : SectionLaw a (p.join (Term.div ◆ p)) (Term.div ◆ p)
  | read : SectionLaw a (Term.c ▹ sectionTerm a) ((Term.c ▹ restrict a) ◆ a.fixedTerm)
  | absorb (x : Term) : SectionLaw a (restrict a ▹ (sectionTerm a ▹ x)) (restrict a ▹ x)

variable {a : Alphabet}

theorem SectionLaw.sound (h : a.OrbitValid) {x y : Term} (e : SectionLaw a x y) :
    value x = value y := by
  cases e with
  | commute => rw [join_value,join_value,sup_comm]
  | over =>
    rw [LocalData.order_iff,value_comp,Merge.value_div]
    exact (Kernel.consequence ..).mpr fun _ => id
  | read =>
    simp only [value_app,value_comp,section_value,diagonal,
      show value .c = embed (Algebra.denote Term.c) from rfl]
    apply ext_app
    intro t
    apply ext_app
    intro u
    rw [comp_apply,tran_apply,tran_apply,comp_apply,Orbit.shift_at]
  | absorb x =>
    have d := (Samples.generated h.toOrbitSplit).2
    rw [value_app,value_app,value_app,section_value,restrict_at,Finite.value_fixed,
      ← comp_apply,d]

def augmented (a : Alphabet) : Alphabet :=
  { a with extra := fun x y => (enriched a).extra x y ∨ SectionLaw a x y }

theorem augmented_valid (h : a.OrbitValid) : (augmented a).OrbitValid where
  toOrbitSplit := h.toOrbitSplit
  sound := fun e => Or.elim e (enrichValid h).sound (SectionLaw.sound h)

structure Support (a : Alphabet) (l : Log) : Prop where
  ev : Evaluates l a
  ord : Ordered l a
  sectionEq : ∀ {x y}, SectionLaw a x y → l.Same a x y

theorem augmented_support (a : Alphabet) : Support (augmented a) empty where
  ev u := LocalData.convert _ (.extra (.inl (.inl (.inr (.inl u)))))
  ord u := LocalData.convert _ (.extra (.inl (.inl (.inr (.inr u)))))
  sectionEq u := by
    cases u with
    | commute x y => exact LocalData.convert _ (.extra (.inl (.inr (.commute x y))))
    | over p => exact LocalData.convert _ (.extra (.inl (.inr (.over p))))
    | read => exact LocalData.convert _ (.extra (.inl (.inr .read)))
    | absorb x => exact LocalData.convert _ (.extra (.inl (.inr (.absorb x))))

theorem Support.weaken (h : Support a empty) (l : Log) : Support a l where
  ev u := Respects.same (Simulates.nil a l).eq (h.ev u)
  ord u := Respects.same (Simulates.nil a l).eq (h.ord u)
  sectionEq u := Respects.same (Simulates.nil a l).eq (h.sectionEq u)

end Feedback

end Hstar.Observation.Completion.Reflection
