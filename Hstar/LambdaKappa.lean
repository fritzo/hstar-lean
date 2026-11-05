module

public import Hstar.Constants
import Mathlib.Tactic.Widget.Calc

/-!
# Finite lambda-kappa syntax for Böhm approximants

Variables use scoped de Bruijn indices. Lambda introduces index zero; kappa
is an explicit constant function and leaves its body's context unchanged.
The `Normal` predicate allows a finite join at every node. Infinitary trees
and the approximation theorem are not asserted by this finite syntax.
-/

@[expose] public section

namespace Hstar

inductive LambdaKappa : Nat → Type where
  | var {n : Nat} : Fin n → LambdaKappa n
  | bot {n : Nat} : LambdaKappa n
  | top {n : Nat} : LambdaKappa n
  | app {n : Nat} : LambdaKappa n → LambdaKappa n → LambdaKappa n
  | join {n : Nat} : LambdaKappa n → LambdaKappa n → LambdaKappa n
  | lam {n : Nat} : LambdaKappa (n + 1) → LambdaKappa n
  | kon {n : Nat} : LambdaKappa n → LambdaKappa n

namespace LambdaKappa

/-- Convert the newest de Bruijn index to the variable eliminated by abstraction. -/
def unbind {n : Nat} : Fin (n + 1) → Option (Fin n) := Fin.cases none some

def toExpr {n : Nat} : LambdaKappa n → Expr (Fin n)
  | .var v => .var v
  | .bot => .const .bottom
  | .top => .const .top
  | .app f x => .app (toExpr f) (toExpr x)
  | .join x y => .app (.app (.const .j) (toExpr x)) (toExpr y)
  | .lam body => ((toExpr body).rename unbind).abstract
  | .kon body => .app (.const .k) (toExpr body)

/-- Compilation produces only finite S/K/J syntax. -/
def compile (t : LambdaKappa 0) : Term := (t.toExpr.rename Fin.elim0).close

def head {n : Nat} (v : Fin n) (args : List (LambdaKappa n)) : LambdaKappa n :=
  args.foldl .app (.var v)

/-- Finite normal approximants, with joins permitted throughout the tree. -/
inductive Normal : {n : Nat} → LambdaKappa n → Prop where
  | bot {n : Nat} : Normal (.bot : LambdaKappa n)
  | top {n : Nat} : Normal (.top : LambdaKappa n)
  | join {n : Nat} {x y : LambdaKappa n} : Normal x → Normal y → Normal (.join x y)
  | lam {n : Nat} {body : LambdaKappa (n + 1)} : Normal body → Normal (.lam body)
  | kon {n : Nat} {body : LambdaKappa n} : Normal body → Normal (.kon body)
  | head {n : Nat} (v : Fin n) (args : List (LambdaKappa n)) :
      (∀ t ∈ args, Normal t) → Normal (head v args)

open Observation (Behavior)

def denote {n : Nat} (env : Fin n → Behavior) (t : LambdaKappa n) : Behavior :=
  Algebra.eval env t.toExpr

theorem denote_lam_apply {n : Nat} (env : Fin n → Behavior) (body : LambdaKappa (n + 1))
    (x : Behavior) :
    Observation.Behavior.app (denote env (.lam body)) x = denote (Fin.cases x env) body := by
  calc
    Observation.Behavior.app (denote env (.lam body)) x =
        Algebra.eval (Algebra.extend env x) (body.toExpr.rename unbind) :=
      Algebra.abstract_apply _ env x
    _ = Algebra.eval (fun v => Algebra.extend env x (unbind v)) body.toExpr :=
      Algebra.eval_rename _ _ _
    _ = denote (Fin.cases x env) body := by
      congr 1
      funext v
      refine Fin.cases ?_ (fun i => ?_) v
      · rfl
      · rfl

theorem denote_kon_apply {n : Nat} (env : Fin n → Behavior) (body : LambdaKappa n)
    (x : Behavior) :
    Observation.Behavior.app (denote env (.kon body)) x = denote env body :=
  Algebra.k_apply _ _

theorem denote_join {n : Nat} (env : Fin n → Behavior) (x y : LambdaKappa n) :
    denote env (.join x y) = denote env x ⊔ denote env y := Algebra.j_apply _ _

theorem denote_compile (t : LambdaKappa 0) :
    (Algebra.denote t.compile : Behavior) = denote Fin.elim0 t := by
  rw [compile, Algebra.denote_close, Algebra.eval_rename]
  congr 1
  funext v
  exact Fin.elim0 v

def identity : LambdaKappa 0 := .lam (.var 0)

theorem identity_normal : Normal identity := .lam (.head 0 [] (by simp))

theorem identity_denote : denote Fin.elim0 identity = (Algebra.denote .identity : Behavior) := by
  apply Algebra.ext
  intro x
  exact (denote_lam_apply Fin.elim0 (.var 0) x).trans (Algebra.identity_apply x).symm

end LambdaKappa
end Hstar
