module

public import Hstar.Oracle.ChurchLean
import Hstar.Oracle.ChurchNaturality
import Hstar.Oracle.ChurchTreeProgram

/-! # The compiled Lean fold acts correctly on arbitrary untyped constructors -/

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
open scoped Algebra
open Computation (operations operational)
variable {k : Nat} [CombinatoryAlgebra A]

def curry : (k : Nat) → A → Arrows A k
  | 0, x => x
  | k+1, f => fun x => curry k (f ⬝ x)

def interpret (sig : Signature n) (a : Fin n → A) : Folds.Algebra sig A :=
  fun i => curry (sig i) (a i)

theorem fold_at (a : Fin n → A) (t : Part sig k) :
    Folds.fold (interpret sig a) t = curry k (eval (operations A) a (erase t)) := by
  induction t with
  | symbol => rfl
  | app f x ih jh =>
    rw [Folds.fold,ih,jh]
    rfl

theorem act (i : Natural f) (r : A) (a : Fin n → A) :
    run (operations A) ((Algebra.denote (program f) : A) ⬝ r) a =
      f A (interpret sig a) := by
  have e := quoted (readTree f) (operational A) (Algebra.denote I) r a
  apply e.trans
  have z : f A (interpret sig a) = denote (tree f) A (interpret sig a) :=
    congrArg (fun t : Folds.Product sig => t A (interpret sig a)) (law i).symm
  rw [z,denote,fold_at]
  rfl

def bare (f : Folds.Product sig) := program f ▹ I

theorem bare_at (i : Natural f) (a : Fin n → A) :
    run (operations A) (Algebra.denote (bare f)) a = f A (interpret sig a) :=
  act i _ _

end Native
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
