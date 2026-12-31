module

public import Hstar.Oracle.ChurchLean
import Hstar.Oracle.ChurchNaturality

/-! # Equality testing defeats compilation of unrestricted polymorphic Lean functions -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc
namespace Parametric
variable {g h l : Telescope} {a c : SortExpr} {p : Proposition}
local notation "X" => DependentSyntax.Expr
variable {v w z : X}
local infixl:65 " •ₐ " => o.ap
namespace Fold
open DependentSyntax.Church
variable {sig : Signature n}
namespace Native
open Folds
variable {f g : Folds.Product sig}
namespace Collision

def three : Signature 3 := fun _ => 0

def third : Folds.Product three := fun _ a => a 2

open Classical in
noncomputable def choose (x y z : A) := if x = y then x else z

noncomputable def inspect : Folds.Product three :=
  fun A a => choose (A := A) (a 0) (a 1) (a 2)

theorem yes (x y z : A) (h : x = y) : choose x y z = x := ite_eq_left h
theorem no (x y z : A) (h : x ≠ y) : choose x y z = z := ite_eq_right h

theorem natural : Natural third := fun _ _ _ _ _ h => h 2

theorem distinct : inspect ≠ third := by
  intro i
  let a : Folds.Algebra three Bool := fun j => decide (j.val = 2)
  have e := congrArg (fun f : Folds.Product three => f Bool a) i
  exact Bool.false_ne_true ((yes false false true rfl).symm.trans e)

theorem other (a : Folds.Algebra three A) (h : a 0 ≠ a 1) : inspect A a = third A a := by
  exact no (A := A) _ _ _ h

theorem at_zero (i : Fin 3) : Folds.initial three i = Folds.Part.symbol (sig := three) i := by
  exact Folds.roll.eq_1 _

theorem identical : tree inspect = tree third := by
  have h : Folds.initial three 0 ≠ Folds.initial three 1 := by
    rw [at_zero,at_zero]
    intro e
    exact (by decide : (0 : Fin 3) ≠ 1) (Tree.symbol.inj (congrArg erase e))
  exact other _ h

theorem failure : ¬ Natural inspect :=
  fun i => distinct ((Folds.ext i natural).mp identical)

theorem collision : program inspect = program third :=
  congrArg (fun t : Folds.Data three => treeTerm (erase t)) identical

end Collision
end Native
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
