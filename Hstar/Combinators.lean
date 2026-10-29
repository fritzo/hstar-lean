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

/-- Correctness of three consecutive bracket abstractions. -/
private theorem abstract_apply_three
    (body : Expr (Option (Option (Option Empty)))) (x y z : Term) :
    Reduces (.app (.app (.app (Expr.close body.abstract.abstract.abstract) x) y) z)
      (body.eval (Expr.extend (Expr.extend (Expr.extend Empty.elim x) y) z)) :=
  (((Expr.abstract_apply body.abstract.abstract Empty.elim x).app_left y).app_left z).trans
    (((Expr.abstract_apply body.abstract (Expr.extend Empty.elim x) y).app_left z).trans
      (Expr.abstract_apply body (Expr.extend (Expr.extend Empty.elim x) y) z))

theorem b_apply (f g x : Term) :
    Reduces (.app (.app (.app .b f) g) x) (.app f (.app g x)) :=
  abstract_apply_three _ f g x

theorem c_apply (f x y : Term) :
    Reduces (.app (.app (.app .c f) x) y) (.app (.app f y) x) :=
  abstract_apply_three _ f x y

theorem w_apply (f x : Term) :
    Reduces (.app (.app .w f) x) (.app (.app f x) x) :=
  ((Expr.abstract_apply _ Empty.elim f).app_left x).trans
    (Expr.abstract_apply _ (Expr.extend Empty.elim f) x)

theorem pair_apply (r t f : Term) :
    Reduces (.app (.app (.app .pair r) t) f) (.app (.app f r) t) :=
  abstract_apply_three _ r t f

theorem comp_apply (f g x : Term) :
    Reduces (.app (.comp f g) x) (.app f (.app g x)) :=
  b_apply f g x

end Hstar
