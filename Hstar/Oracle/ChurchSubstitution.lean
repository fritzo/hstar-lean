module

public import Hstar.Oracle.ChurchAction
public import Hstar.Oracle.ChurchBackground
public import Hstar.Oracle.ChurchHole
import Hstar.Oracle.AuditPrograms

/-! # Filling a hole by a finite substitution combinator at each arity -/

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

def subst : Nat → Term
  | 0 => I
  | n+1 => Term.s ◆ (Term.b ▹ subst n) ◆ Term.c

theorem step (k : Nat) (f x a : A) :
    V(subst (k+1)) ⬝ f ⬝ x ⬝ a = V(subst k) ⬝ (V(.c) ⬝ f ⬝ a) ⬝ (x ⬝ a) := by
  rw [subst,Audit.compose,Audit.compose,Audit.act,Algebra.s_apply,Algebra.b_apply]

theorem subst_at (a : Fin n → A) (f x : A) :
    run (operations A) (V(subst n) ⬝ f ⬝ x) a =
      run (operations A) (f ⬝ run (operations A) x a) a := by
  induction n generalizing f x with
  | zero => rw [subst,Algebra.identity_apply]; rfl
  | succ n ih =>
    rw [run]
    change run (operations A) (V(subst (n+1)) ⬝ f ⬝ x ⬝ a 0) _ = _
    rw [step,ih,Algebra.c_apply]
    rfl

theorem insert (a : Fin n → A) (x : A) :
    interpret (Folds.extend sig) (Fin.cases x a) = Folds.insert x (interpret sig a) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ => rfl

theorem hole_at (i : Natural z) (a : Fin n → A) (x : A) :
    run (operations A) (V(bare z) ⬝ x) a = z A (Folds.insert x (interpret sig a)) := by
  rw [← insert,← bare_at i]
  rfl

theorem compute (i : Natural z) (j : Natural f) (e : Background.Extensional A) :
    V(subst n ▹ bare z ▹ bare f) = V(bare (fill z f)) := by
  apply Background.remove (n := n) e
  intro a
  rw [Audit.act,Audit.act,subst_at,hole_at i,bare_at j,bare_at (i.fill j)]
  rfl

theorem substitute (d : Work.Direct.equations ⊆ s) (i : Natural z) (j : Natural f) :
    Proves s (.eq (subst n ▹ bare z ▹ bare f) (bare (fill z f))) := by
  apply Work.Direct.basic d
  apply Delta.red.beta
  exact compute i j Audit.open_base.ext

theorem compile_eq (d : Work.Direct.equations ⊆ s) (i : Natural z) (j : Natural f)
    (h : fill z f = g) : Proves s (.eq (subst n ▹ bare z ▹ bare f) (bare g)) :=
  h ▸ substitute d i j

end Native
end Fold
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
