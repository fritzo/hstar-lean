module

public import Aesop.BuiltinRules
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Basic
public import Mathlib.Tactic.ToDual

/-!
# Church-style System F syntax

Type variables and term variables have separate scopes. Index zero is the
innermost variable in its scope. Term abstractions carry a domain type,
and type abstraction and instantiation are explicit.
-/

@[expose] public section

namespace Hstar.SystemF

/-- A type with `n` available type variables. -/
inductive Ty : Nat → Type
  | var {n : Nat} : Fin n → Ty n
  | arr {n : Nat} : Ty n → Ty n → Ty n
  | all {n : Nat} : Ty (n + 1) → Ty n

/-- Extend a renaming under a binder, fixing the new variable. -/
def liftRenaming {n p : Nat} (ρ : Fin n → Fin p) : Fin (n + 1) → Fin (p + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

namespace Ty

def rename {n p : Nat} (ρ : Fin n → Fin p) : Ty n → Ty p
  | .var i => .var (ρ i)
  | .arr a b => .arr (a.rename ρ) (b.rename ρ)
  | .all b => .all (b.rename (liftRenaming ρ))

def liftSubst {n p : Nat} (σ : Fin n → Ty p) : Fin (n + 1) → Ty (p + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

def subst {n p : Nat} (σ : Fin n → Ty p) : Ty n → Ty p
  | .var i => σ i
  | .arr a b => .arr (a.subst σ) (b.subst σ)
  | .all b => .all (b.subst (liftSubst σ))

def instantiate {n : Nat} (body : Ty (n + 1)) (a : Ty n) : Ty n :=
  body.subst (Fin.cases a Ty.var)

end Ty

/-- A term with `n` available type variables and `m` available term variables. -/
inductive Tm : Nat → Nat → Type
  | var {n m : Nat} : Fin m → Tm n m
  | lam {n m : Nat} : Ty n → Tm n (m + 1) → Tm n m
  | app {n m : Nat} : Tm n m → Tm n m → Tm n m
  | tlam {n m : Nat} : Tm (n + 1) m → Tm n m
  | tapp {n m : Nat} : Tm n m → Ty n → Tm n m

/-- The five typing rules for explicitly typed System F. Scope of types in
the context enforces the side condition on type abstraction. -/
inductive HasType : {n m : Nat} → (Fin m → Ty n) → Tm n m → Ty n → Prop
  | var {n m : Nat} {Γ : Fin m → Ty n} (i : Fin m) : HasType Γ (.var i) (Γ i)
  | lam {n m : Nat} {Γ : Fin m → Ty n} {a b : Ty n} {body : Tm n (m + 1)} :
      HasType (Fin.cases a Γ) body b → HasType Γ (.lam a body) (.arr a b)
  | app {n m : Nat} {Γ : Fin m → Ty n} {a b : Ty n} {f x : Tm n m} :
      HasType Γ f (.arr a b) → HasType Γ x a → HasType Γ (.app f x) b
  | tlam {n m : Nat} {Γ : Fin m → Ty n} {b : Ty (n + 1)} {body : Tm (n + 1) m} :
      HasType (fun i => (Γ i).rename Fin.succ) body b → HasType Γ (.tlam body) (.all b)
  | tapp {n m : Nat} {Γ : Fin m → Ty n} {b : Ty (n + 1)} {f : Tm n m} (a : Ty n) :
      HasType Γ f (.all b) → HasType Γ (.tapp f a) (b.instantiate a)

end Hstar.SystemF
