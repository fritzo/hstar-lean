module

public import Hstar.Oracle.ChurchOperator
import Hstar.Oracle.AuditPrograms

/-! # Substitution at each arity is a split injection on all programs -/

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

def consts : Nat → Term
  | 0 => I
  | n+1 => K ◆ consts n

theorem consts_at (a : Fin n → A) (x : A) : run (operations A) (V(consts n) ⬝ x) a = x := by
  induction n with
  | zero => rw [consts,Algebra.identity_apply]; rfl
  | succ n ih =>
    rw [run]
    change run (operations A) (V(consts (n+1)) ⬝ x ⬝ a 0) _ = _
    rw [consts,Audit.compose,Algebra.k_apply,ih]

theorem cancel (e : Background.Extensional A) (n : Nat) (f x : A) :
    V(subst n) ⬝ f ⬝ (V(consts n) ⬝ x) = f ⬝ x := by
  apply Background.remove (n := n) e
  intro a
  rw [subst_at,consts_at]

theorem retract (d : Work.Direct.equations ⊆ s) (n : Nat) (f : Term) :
    Proves s (.eq ((subst n ▹ f) ◆ consts n) f) := by
  apply Work.Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro x
  rw [Audit.compose,Audit.act,cancel Audit.open_base.ext]

theorem recover_input (d : Work.Direct.equations ⊆ s) (z : Folds.Op sig) (x : Term) :
    Proves s (.eq (operator z ▹ (consts n ▹ x)) (bare z ▹ x)) := by
  apply Work.Direct.basic d
  apply Delta.red.beta
  exact cancel Audit.open_base.ext n _ _

def decoder (n : Nat) := K ◆ Term.c ▹ Term.b ▹ consts n

theorem decode (i : Natural z) (e : Background.Extensional A) :
    V(decoder n) ⬝ V(operator z) = V(program z) := by
  rw [decoder,Audit.compose,Audit.act,Audit.act,Algebra.c_apply]
  apply e; intro r
  rw [Algebra.k_apply]
  apply e; intro x
  rw [Algebra.b_apply,operator,Audit.act,cancel e]
  apply Background.remove (n := n) e
  intro a
  rw [hole_at i]
  have l := act i r (Fin.cases x a)
  rw [insert] at l
  exact l.symm

theorem restore (d : Work.Direct.equations ⊆ s) (i : Natural z) :
    Proves s (.eq (decoder n ▹ operator z) (program z)) := by
  apply Work.Direct.basic d
  apply Delta.red.beta
  exact decode i Audit.open_base.ext

end Native
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
