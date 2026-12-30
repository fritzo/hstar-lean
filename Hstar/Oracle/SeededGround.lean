module

public import Hstar.Oracle.AuditFeedbackGround
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.FormationInitial
public import Hstar.Oracle.SeededTerms

/-! # Ground equations for reading normalized predicates
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Hstar.Algebra
open LocalData Sequent
open Reflection.Finite (Alphabet)
open Formal (pointwise first second)
open DataTerms (value)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
namespace Seeded.Ground

/-- Three program equations in addition to the three formation equations. -/
inductive Law (a : Alphabet) : Term → Term → Prop where
  | strict : Law a (Term.div ◆ (Term.k ▹ Term.bottom)) (Term.k ▹ Term.bottom)
  | least : Law a (Finite.bin .j .identity (Term.k ▹ Term.bottom)) .identity
  | cover : Law a (Finite.bin .j (probe a .identity) (probe a (upper a))) (probe a (upper a))

def base (a : Alphabet) := Audit.background (Law a) a
def initial (a : Alphabet) := Feedback.Formation.initial (base a)
def setup (a : Alphabet) := (initial a).extend (base a)

variable {a : Alphabet} {x y : Term}

theorem Law.sound (h : a.OrbitValid) (u : Law a x y) : value x = value y := by
  cases u with
  | strict => exact Equation.sound h .strict
  | least => exact Equation.sound h .least
  | cover => exact Equation.sound h .cover

theorem valid (h : a.OrbitValid) : (setup a).OrbitValid := by
  have v : (base a).OrbitValid := Audit.background_valid h (Law.sound h)
  exact ((Feedback.Formation.reached (base a) (r := Feedback.both (base a)) id).correct
    v (Feedback.safe_both v)).extendsValid v

theorem given (e : Law a x y) : term (setup a) x = term (setup a) y :=
  LocalData.convert _ (.extra (.inl (.extra e)))

theorem pure (e : Audit.Basis.Derives x y) (a : Alphabet) :
    term (setup a) x = term (setup a) y :=
  LocalData.convert _ (.extra (.inl (.base e)))

theorem evaluations (a : Alphabet) : Feedback.Evaluates (initial a) (base a) :=
  fun e => pure (Audit.evaluation e) a

theorem exact (d : Audit.Closed (a.k ▹ a.z) .k) (x y : Term) :
    term (setup a) x = term (setup a) y ↔
      Audit.Generated (Audit.recorded (Law a) (initial a)) x y :=
  Audit.same_iff _ d _ _ _

open Audit (open_base compose act)

theorem conversion (a : Alphabet) (d : v(x) = v(y)) :
    term (setup a) x = term (setup a) y :=
  pure ((Audit.Basis.exact_iff ..).mpr ((Audit.closed_iff ..).mpr d)) a

theorem applyBox (a : Alphabet) :
    term (setup a) (pointwise (Feedback.boxTerm ◆ first) second) =
      term (setup a) (pointwise second first) := by
  apply conversion
  apply open_base.ext
  intro t
  simp only [pointwise,Feedback.boxTerm,compose,act,Algebra.s_apply,Algebra.c_apply,
    Algebra.identity_apply]

theorem read (a : Alphabet) (f x : Term) :
    term (setup a) (pointwise (normal a ◆ f) x) =
      term (setup a) (pointwise (observe a ◆ x) ((Term.b ▹ Term.div) ◆ f)) := by
  apply conversion
  apply open_base.ext
  intro t
  simp only [normal,pointwise,observe,Feedback.sectionTerm,DataTerms.shift,restrict,
    Finite.Alphabet.choose,compose,act,Algebra.b_apply,Algebra.c_apply,Algebra.s_apply]

theorem testAt (a : Alphabet) (f x : Term) :
    term (setup a) (pointwise ((Term.b ▹ Term.div) ◆ f) x) =
      term (setup a) (Term.div ◆ pointwise f x) := by
  apply conversion
  apply open_base.ext
  intro t
  simp only [pointwise,compose,act,Algebra.b_apply,Algebra.s_apply]

end Seeded.Ground

end Hstar.Observation.Completion.Reflection
