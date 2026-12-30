module

public import Hstar.Oracle.SamplingProjection
public import Hstar.Oracle.FeedbackImport
public import Hstar.Oracle.FeedbackRules

/-! # One positive export rule for pointwise restrictions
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

def on (r : Term) := Raw.eq (Term.c ▹ r) boxTerm

def via (r x y : Term) : Exchange := ⟨r ▹ x,r ▹ y,on r,Raw.eq x y⟩

def sectionTerm (a : Alphabet) := DataTerms.shift a.fixedTerm ◆ restrict a

def hide (p : Term) := Term.j ▹ (Term.div ◆ p)

/-- Three ways to certify a restriction, all on raw finite programs. -/
inductive Scope (a : Alphabet) : Term → Prop where
  | full : Scope a .identity
  | generated : Scope a (sectionTerm a)
  | zeroes (p : Term) : Scope a (hide p)

variable {a : Alphabet} {r : Term}

theorem section_value (a : Alphabet) :
    value (sectionTerm a) = diagonal (value (restrict a)) (value a.fixedTerm) := by
  simp only [sectionTerm,DataTerms.shift,value_comp,value_app]
  rfl

theorem Scope.sound (h : a.OrbitValid) (s : Scope a r) : Restriction (value r) := by
  cases s with
  | full => exact Samples.all
  | generated =>
    rw [section_value,restrict_at,Finite.value_fixed]
    exact (Samples.generated h.toOrbitSplit).1
  | zeroes p =>
    rw [hide,value_app,value_comp,Merge.value_div]
    exact masked _

theorem via_iff (h : a.OrbitValid) (s : Restriction (value r)) (x y : Term) :
    (via r x y).Logical ↔ (via r x y).Native := by
  change Valid (on r) (Raw.eq x y) ↔ value (r ▹ x) = value (r ▹ y)
  rw [value_app,value_app,s.compare,valid_iff h,consequence_at]
  simp only [on,eq_at,value_app,boxTerm]
  rfl

/-- All logical and ordinary premises of the rule are positive.
The only additional predicate is unary. -/
inductive Output (u : Term → Prop) : Exchange → Prop where
  | project {r : Term} (s : u r) (x y : Term) : Output u (via r x y)

def project (u : Term → Prop) : Feedback.Rules := ⟨fun _ => False,Output u⟩

theorem safe_project (h : a.OrbitValid) {u : Term → Prop}
    (d : ∀ {r}, u r → Restriction (value r)) : Safe (project u) where
  inward e := False.elim e
  outward e := by
    cases e with
    | project s x y => exact (via_iff h (d s) x y).mp

theorem safe_scope (h : a.OrbitValid) : Safe (project (Scope a)) :=
  safe_project h (Scope.sound h)

end Feedback

end Hstar.Observation.Completion.Reflection
