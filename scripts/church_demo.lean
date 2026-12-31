import Hstar.Oracle.ChurchFast
import Hstar.Oracle.ChurchSubstitution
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

/- The same tree from an actual Lean function. -/
open Hstar.Observation.Completion.Reflection.FirstOrder.Translation.Parametric.Fold.Native

def twice : Folds.Product nums := fun A a =>
  let f : A → A := a 1
  f (f (a 0))

theorem twice_natural : Folds.Natural twice := by
  intro A B a b g h
  have z : g (a 0) = b 0 := h 0
  have k : ∀ x : A, g (a 1 x) = b 1 (g x) := h 1
  exact (k _).trans (congrArg (b 1) ((k _).trans (congrArg (b 1) z)))

#eval decide (readTree twice = numeral 2)
#eval decide (readTree twice = recover 20000 512 (wrapped 2))

def zero : Folds.Product nums := fun _ a => a 0
def doubleStep : Folds.Product (Folds.extend nums) := fun A a =>
  let f : A → A := a 2
  f (f (a 0))

theorem step_natural : Folds.Natural doubleStep := by
  intro A B a b g h
  have z : g (a 0) = b 0 := h 0
  have k : ∀ x : A, g (a 2 x) = b 2 (g x) := h 2
  exact (k _).trans (congrArg (b 2) ((k _).trans (congrArg (b 2) z)))

open Hstar.Observation.Completion.Reflection
example : Work.Proves Work.Direct.equations
    (.eq (.app (.app (subst 2) (bare doubleStep)) (bare zero)) (bare twice)) :=
  compile_eq (List.Subset.refl _) step_natural
    (show Folds.Natural zero from fun _ _ _ _ _ h => h 0) rfl
