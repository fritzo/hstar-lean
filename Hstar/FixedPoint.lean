module

public import Hstar.Abstraction

/-!
# A finite fixed-point combinator

Turing's construction has a forward reduction to its own unfolding. This
module proves unfolding and its finite iterations. It does not assert
leastness, convergence, or approximation by bottom-based iterates; those
require the intended observational semantics.
-/

@[expose] public section

namespace Hstar
namespace Term

/-- Turing's auxiliary term, λx f. f (x x f), compiled to SK. -/
def fixedPointAux : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.var none) (.app (.app (.var (some none)) (.var (some none))) (.var none)))))

/-- Turing's fixed-point combinator Θ = (λx f. f (x x f)) (λx f. f (x x f)). -/
def fixedPoint : Term := .app fixedPointAux fixedPointAux

/-- The term obtained by applying f to x exactly n times. -/
def iterate (f : Term) : Nat → Term → Term
  | 0, x => x
  | n + 1, x => .app f (iterate f n x)

end Term

theorem fixedPointAux_apply (x f : Term) :
    Reduces (.app (.app .fixedPointAux x) f) (.app f (.app (.app x x) f)) :=
  Expr.abstract_apply_two _ x f

/-- The finite SK term Θ f reduces to f (Θ f). -/
theorem fixedPoint_unfold (f : Term) :
    Reduces (.app .fixedPoint f) (.app f (.app .fixedPoint f)) :=
  fixedPointAux_apply .fixedPointAux f

/-- A fixed point can be unfolded any finite number of times. -/
theorem fixedPoint_unfold_iterate (f : Term) (n : Nat) :
    Reduces (.app .fixedPoint f) (.iterate f n (.app .fixedPoint f)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (fixedPoint_unfold f).trans (ih.app_right f)

end Hstar
