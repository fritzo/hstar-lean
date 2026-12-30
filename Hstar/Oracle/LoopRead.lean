module

public import Hstar.Oracle.LoopConversion
public import Hstar.Oracle.LoopCallback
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


theorem zeroEq : comp O (B).zeroT = comp (B).ci (B).zeroT := by
  have b : O = comp (T (branch a)) (T a.k) := e.beta (observer a)
  have k : comp (T a.k) (B).zeroT = (B).ap (B).k (T Term.k) := LocalData.convert a .seed
  have l : comp (T (branch a)) ((B).ap (B).k (T Term.k)) =
      comp (B).ci (B).zeroT := by
    apply e.beta (x := branch a ◆ (Term.k ▹ Term.k))
      (y := Feedback.boxTerm ◆ (Term.k ▹ a.z))
    apply open_base.ext
    intro x
    have f : v(branch a) ⬝ v(.k) = v(Feedback.boxTerm) ⬝ v(a.z) := first a
    rw [compose,compose,act,Algebra.k_apply,act,Algebra.k_apply,f]
  rw [b,(B).assoc,k,l]


def callback (e : Reduction a) : Callback (Syntax a) where
  machine := machine a
  observer := O
  tape := R
  branch := T (branch a)
  post := T (post a)
  turn := e.turn
  box := e.box
  kernel u := by
    refine Quotient.inductionOn (s := Finite.conversion (tags a)) u ?_
    intro g
    apply e.beta (x := tape a ◆ (Term.k ▹ g)) (y := Term.k ▹ (tape a ▹ g))
    apply open_base.ext
    intro t
    rw [compose,act,Algebra.k_apply,act,Algebra.k_apply,act]
  decode := e.decode
  zeroEq := e.zeroEq
  head := e.beta (observer a)
  tail := e.beta (later a)
  push := e.beta (Loop.advance a)

include c

theorem get {x : Syntax a} (h : r p ((D).pull x)) (u : Syntax a) :
    r p (Cell.eq (sub (comp R u) x) (sub u x)) :=
  e.callback.get c h u

theorem recover {x u v : Syntax a} (h : r p ((D).pull x))
    (d : r p (Cell.eq (comp R u) (comp R v))) :
    r p (Cell.eq (sub u x) (sub v x)) :=
  e.callback.recover c h d

theorem extract (u : Syntax a) : r D (Cell.eq (comp ((B).ap R u) I) u) :=
  e.callback.extract c u

theorem reads : Reads r D (machine a) :=
  e.callback.reads c

end Reduction
end Loop

end Hstar.Observation.Completion.Reflection
