import Hstar.Abstraction

/-!
# Derived combinators

All definitions compile lambda-written expressions to finite SKJ syntax.
The application laws follow from bracket abstraction and S/K reduction.
-/

namespace Hstar

private def v0 {α : Type} : Expr (Option α) := .var none
private def v1 {α : Type} : Expr (Option (Option α)) := .var (some none)
private def v2 {α : Type} : Expr (Option (Option (Option α))) := .var (some (some none))

namespace Term

/-- Composition combinator: B f g x = f (g x). -/
def b : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app v2 (.app v1 v0)))))

/-- Exchange combinator: C f x y = f y x. -/
def c : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app (.app v2 v0) v1))))

/-- Duplication combinator: W f x = f x x. -/
def w : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.app v1 v0) v0)))

/-- Church pair constructor: pair r s f = f r s. -/
def pair : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app (.app v0 v2) v1))))

/-- Composition as a derived binary operation on terms. -/
def comp (f g : Term) : Term := .app (.app b f) g

end Term

theorem b_apply (f g x : Term) :
    Reduces (.app (.app (.app .b f) g) x) (.app f (.app g x)) :=
  Expr.abstract_apply_three _ f g x

theorem c_apply (f x y : Term) :
    Reduces (.app (.app (.app .c f) x) y) (.app (.app f y) x) :=
  Expr.abstract_apply_three _ f x y

theorem w_apply (f x : Term) :
    Reduces (.app (.app .w f) x) (.app (.app f x) x) :=
  Expr.abstract_apply_two _ f x

theorem pair_apply (r t f : Term) :
    Reduces (.app (.app (.app .pair r) t) f) (.app (.app f r) t) :=
  Expr.abstract_apply_three _ r t f

theorem comp_apply (f g x : Term) :
    Reduces (.app (.comp f g) x) (.app f (.app g x)) :=
  b_apply f g x

end Hstar
