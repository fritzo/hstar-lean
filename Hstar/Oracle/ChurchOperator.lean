module

public import Hstar.Oracle.ChurchContext
public import Hstar.Oracle.ChurchSubstitution
import Hstar.Oracle.AuditPrograms

/-! # A representation by ordinary program composition on all arguments -/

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
variable {z : Folds.Product (Folds.extend sig)}
local notation "V(" t ")" => (Algebra.denote t : A)
variable {w : Folds.Op sig}

def operator (z : Folds.Op sig) := subst n ▹ bare z

theorem operator_at (i : Natural z) (a : Fin n → A) (x : A) :
    run (operations A) (V(operator z) ⬝ x) a =
      z A (Folds.insert (run (operations A) x a) (interpret sig a)) := by
  rw [operator,Audit.act,subst_at,hole_at i]

theorem preserve (i : Natural z) (j : Natural w) (e : Background.Extensional A) :
    V(operator (Folds.compose z w)) = V(operator z ◆ operator w) := by
  apply e
  intro x
  apply Background.remove (n := n) e
  intro a
  rw [Audit.compose,operator_at (i.compose j),operator_at i,operator_at j]
  rfl

theorem unit (sig : Signature n) (e : Background.Extensional A) :
    V(operator (Folds.hole sig)) = V(I) := by
  apply e
  intro x
  apply Background.remove (n := n) e
  intro a
  rw [Algebra.identity_apply,operator_at (hole_natural sig)]
  rfl

theorem composition (d : Work.Direct.equations ⊆ s) (i : Natural z) (j : Natural w) :
    Proves s (.eq (operator (Folds.compose z w)) (operator z ◆ operator w)) := by
  apply Work.Direct.basic d
  apply Delta.red.beta
  exact preserve i j Audit.open_base.ext

theorem identity (d : Work.Direct.equations ⊆ s) (sig : Signature n) :
    Proves s (.eq (operator (hole sig)) I) := by
  apply Work.Direct.basic d
  apply Delta.red.beta
  exact unit sig Audit.open_base.ext

end Native
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
