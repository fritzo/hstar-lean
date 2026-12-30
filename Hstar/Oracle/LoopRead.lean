module

public import Hstar.Oracle.LoopConversion
import Hstar.Oracle.AuditPrograms

/-! # Reading equality of callback streams in the proof calculus
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Hstar.Algebra
open Audit (open_base act compose)
open LocalData (tags term)
open Reflection.Finite (Alphabet Program)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
variable {a : Alphabet}

open LocalData (Syntax machine)
open Sequent Sequent.Guarded
local notation "T" => term a
local notation "B" => basis (Syntax a)
local notation "D" => Base.guard (stream a) a
local notation "O" => term a (Base.observer (stream a))
local notation "R" => term a (tape a)
local notation "I" => Shallow.Basis.i (basis (Syntax a))
local notation "comp" => Shallow.Basis.dot (basis (Syntax a))
local notation "sub" => Shallow.Basis.sub (basis (Syntax a))
local notation "Q" => Cell (Syntax a)
variable {r : Cell (Syntax a) → Cell (Syntax a) → Prop} {p : Cell (Syntax a)}
variable (e : Reduction a) (c : Logic r)

namespace Reduction
include e

theorem turn (x u : Syntax a) :
    sub (comp O x) u = sub (comp R u) x := by
  refine Quotient.inductionOn₂ (s₁ := Finite.conversion (tags a))
    (s₂ := Finite.conversion (tags a)) x u ?_
  intro f g
  apply e.beta (x := Formal.pointwise ((stream a).observer ◆ f) g)
    (y := Formal.pointwise (tape a ◆ g) f)
  apply open_base.ext
  intro t
  rw [Audit.shared,Audit.shared,compose,compose,stream,act,Algebra.c_apply]

theorem box (x u : Syntax a) :
    sub (comp (B).ci x) u = sub u x := by
  refine Quotient.inductionOn₂ (s₁ := Finite.conversion (tags a))
    (s₂ := Finite.conversion (tags a)) x u ?_
  intro f g
  apply e.beta (x := Formal.pointwise (Feedback.boxTerm ◆ f) g) (y := Formal.pointwise g f)
  apply open_base.ext
  intro t
  rw [Audit.shared,Audit.shared,compose,Feedback.boxTerm,act,Algebra.c_apply,Algebra.identity_apply]

include c

theorem get {x : Syntax a} (h : r p ((D).pull x)) (u : Syntax a) :
    r p (Cell.eq (sub (comp R u) x) (sub u x)) := by
  change r p ((Cell.eq O (B).ci).pull x) at h
  rw [Cell.eq_pull] at h
  have d := Machine.applyTo c h u
  rwa [e.turn,e.box] at d

theorem recover {x u v : Syntax a} (h : r p ((D).pull x))
    (d : r p (Cell.eq (comp R u) (comp R v))) :
    r p (Cell.eq (sub u x) (sub v x)) :=
  Machine.chain c (Machine.flipEq c (e.get c h u))
    (Machine.chain c (Machine.applyTo c d x) (e.get c h v))

theorem extract (u : Syntax a) : r D (Cell.eq (comp ((B).ap R u) I) u) := by
  have d : r D ((D).pull I) := by rw [pull_id]; exact c.refl _
  have z := e.get c d ((B).ap (B).k u)
  have k : comp R ((B).ap (B).k u) = (B).ap (B).k ((B).ap R u) := by
    refine Quotient.inductionOn (s := Finite.conversion (tags a)) u ?_
    intro g
    apply e.beta (x := tape a ◆ (Term.k ▹ g)) (y := Term.k ▹ (tape a ▹ g))
    apply open_base.ext
    intro t
    rw [compose,act,Algebra.k_apply,act,Algebra.k_apply,act]
  rw [k,(machine a).applyConst,(machine a).applyConst,(B).right u] at z
  exact z

theorem reads : Reads r D (machine a) := by
  have x := e.extract c (T (a.k ◆ a.s))
  have y := e.extract c (T Term.inr)
  exact Machine.chain c (Machine.flipEq c x)
    (by change r D (Cell.eq (comp (T (tape a ▹ (a.k ◆ a.s))) I) (T Term.inr))
        rw [e.decode]; exact y)

end Reduction

end Loop

end Hstar.Observation.Completion.Reflection
