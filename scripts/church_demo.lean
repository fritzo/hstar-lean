import Hstar.Oracle.ChurchFast
import Hstar.Oracle.ChurchTyping
open Hstar.DependentSyntax
open Hstar.DependentSyntax.Church
open Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Computation

/- A zero constructor and a unary constructor. -/
def nums : Signature 2 := fun i => if i.val = 0 then 0 else 1
def numeral : Nat → Church.Tree 2
 | 0 => .symbol 0
 | n+1 => .app (.symbol 1) (numeral n)
theorem valid (n : Nat) : Fits nums 0 (numeral n) := by
  induction n with
  | zero => exact .symbol 0
  | succ n ih => exact .app (.symbol 1) ih

/- A beta redex surrounding a datum. -/
def wrap (v : Hstar.DependentSyntax.Expr) := Hstar.DependentSyntax.Expr.app (.lam .newest) v

theorem wrapped (k : Nat) : Derives (typed [] (typeOf nums) (wrap (quoteTree (numeral k)))) := by
  have i := formation nums
  have j := quote_typed (valid k)
  exact .convert .empty (.app (.lam i (.use i)) j) (.cancel i j)

def check (k : Nat) : Bool :=
  decide (fast 20000 512 2 (wrap (quoteTree (numeral k))) = some (numeral k))
#eval [0,1,2,5,10,20,50].map check
#eval decide (recover 20000 512 (wrapped 2) = numeral 2)
