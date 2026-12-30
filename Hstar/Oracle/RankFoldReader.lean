module

public import Hstar.Oracle.RankFoldGround
import Hstar.Oracle.SeededPresentation
import Hstar.Oracle.AuditPrograms

/-! # Validating ranks with the data equations

A single positive premise checks that a program is a datum. The same
fold used for arithmetic reads its Church numeral. Every finite rank
has a certificate using only ground conversion.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold
open Hstar.Algebra
open Reflection.Finite (Alphabet Program)
open Seeded.Ground (setup)
open LocalData (tags term restrict)
open Reflection.Seeded (observe)
open Feedback (boxTerm)
open Audit (act compose)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def reader (a : Alphabet) :=
  a.fold ▹ (Term.k ▹ start) ▹ (Term.k ◆ next) ▹ Term.identity

def datum (a : Alphabet) : ℕ → Term
  | 0 => a.z
  | n+1 => a.s ▹ datum a n

/-- The witness is an ordinary program variable of the expanded clause. -/
def Accept (a : Alphabet) (n : Program (tags a)) :=
  ∃ x, Finite.ap (term a (observe a)) x = Finite.ap (term a boxTerm) x ∧
    n = Finite.ap (term a (reader a)) x

section
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
variable {a : Alphabet}

structure DataEquations (a : Alphabet) : Prop where
  seed : v(observe a ◆ (Term.k ▹ a.z)) = v(boxTerm ◆ (Term.k ▹ a.z))
  step : v(restrict a ▹ (observe a ◆ a.s)) = v(restrict a ▹ (boxTerm ◆ a.s))
  head : v(a.k ▹ a.z) = v(.k)
  tail : v(restrict a ▹ (a.k ◆ a.s)) = v(restrict a ▹ Term.inr)

theorem at_data {x f g : Term} (d : v(observe a ▹ x) = v(boxTerm ▹ x))
    (e : v(restrict a ▹ f) = v(restrict a ▹ g)) : v(f ▹ x) = v(g ▹ x) := by
  have point (u : Term) : v(restrict a ▹ u) ⬝ (v(a.fixedTerm) ⬝ v(x)) = v(u ▹ x) := by
    have q := congrArg (fun w => w ⬝ v(u)) d
    change v((Term.c ▹ restrict a) ◆ a.fixedTerm) ⬝ v(x) ⬝ v(u) =
      v(Term.c ▹ Term.identity) ⬝ v(x) ⬝ v(u) at q
    rw [compose,act,act,Algebra.c_apply,Algebra.c_apply,Algebra.identity_apply] at q
    exact q
  rw [← point f,← point g,e]

theorem DataEquations.accepts (h : DataEquations (D := D) a) (n : ℕ) :
    v(observe a ▹ datum a n) = v(boxTerm ▹ datum a n) := by
  induction n with
  | zero =>
    have u := congrArg (fun w => w ⬝ v(.identity)) h.seed
    rw [compose,compose,act,Algebra.k_apply] at u
    exact u
  | succ n ih =>
    have u := at_data ih h.step
    rw [act,act,compose,compose] at u
    exact u

theorem unfold (a : Alphabet) (x : Term) :
    v(reader a) ⬝ v(x) =
      v(a.k ▹ x) ⬝ v(start) ⬝
        (v(.b) ⬝ (v(.c) ⬝ v(Term.k ◆ next) ⬝ v(.identity)) ⬝ v(reader a)) := by
  let step := Shallow.Splits.stepTerm ▹ a.k
  have e : v(a.fold) = v(step) ⬝ v(a.fold) := Audit.unfold_fixed (v(step))
  change v(a.fold) ⬝ v(Term.k ▹ start) ⬝ v(Term.k ◆ next) ⬝ v(.identity) ⬝ v(x) = _
  conv_lhs => rw [e,show v(step) = v(Shallow.Splits.stepTerm) ⬝ v(a.k) from rfl,
    Audit.step_at,act,Algebra.k_apply]
  rfl

theorem DataEquations.read (h : DataEquations (D := D) a) (n : ℕ) :
    v(reader a ▹ datum a n) = v(number n) := by
  induction n with
  | zero => rw [act,unfold,datum,h.head,Algebra.k_apply]; rfl
  | succ n ih =>
    have u := at_data (h.accepts n) h.tail
    rw [act,compose] at u
    change v(a.k ▹ datum a (n + 1)) = v(Term.inr ▹ datum a n) at u
    rw [act,unfold,u,act,Audit.inj,Algebra.b_apply,Algebra.c_apply,compose,Algebra.k_apply]
    exact congrArg (fun w => v(next) ⬝ w) ih

end

theorem equations (a : Alphabet) :
    @DataEquations _ (computes a).model a := by
  let _ := (computes a).model
  constructor
  · rw [(computes a).run,(computes a).run]
    exact Feedback.Formation.ready (Seeded.Ground.base a) 0
  · rw [(computes a).run,(computes a).run]
    exact Feedback.Formation.ready (Seeded.Ground.base a) 1
  · rw [(computes a).run,(computes a).run]
    exact Seeded.Ground.decode a
  · rw [(computes a).run,(computes a).run]
    exact Feedback.Formation.ready (Seeded.Ground.base a) 2

theorem reads (a : Alphabet) (i : ℕ) :
    term (setup a) (reader a ▹ datum a i) = numeral (tags (setup a)) i := by
  let _ := (computes a).model
  have e := (equations a).read i
  rw [(computes a).run,(computes a).run] at e
  exact e

theorem accept_count (a : Alphabet) {n : Program (tags (setup a))} (u : Count n) :
    Accept (setup a) n := by
  obtain ⟨i,rfl⟩ := u.read
  let _ := (computes a).model
  have e := (equations a).accepts i
  rw [(computes a).run,(computes a).run] at e
  exact ⟨term (setup a) (datum a i),e,(reads a i).symm⟩

end Hstar.Observation.Completion.Reflection.RankFold
