module

public import Hstar.Observation
import Mathlib.Tactic.Finiteness.Attr

/-! Locally nameless syntax and finite head derivations for ABIND.
Ordinary lambda and pair binders use de Bruijn indices. The machine opens
them with fresh rigid names and fresh pair names. A forwarding failure is
represented by a finite head witness. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Code)

inductive Atom where
  | rigid (name : Nat)
  | retract (name : Nat)
  | sec (name : Nat)
  deriving DecidableEq, Repr

inductive Expr : Nat → Type where
  | var {n : Nat} (index : Fin n) : Expr n
  | code {n : Nat} (code : Code) : Expr n
  | atom {n : Nat} (name : Atom) : Expr n
  | app {n : Nat} (f x : Expr n) : Expr n
  | join {n : Nat} (f g : Expr n) : Expr n
  | lam {n : Nat} (body : Expr (n + 1)) : Expr n
  | bind {n : Nat} (body : Expr (n + 2)) : Expr n

namespace Expr

def liftRen {n m : Nat} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

def rename {n m : Nat} (ρ : Fin n → Fin m) : Expr n → Expr m
  | .var i => .var (ρ i)
  | .code c => .code c
  | .atom a => .atom a
  | .app f x => .app (f.rename ρ) (x.rename ρ)
  | .join f g => .join (f.rename ρ) (g.rename ρ)
  | .lam b => .lam (b.rename (liftRen ρ))
  | .bind b => .bind (b.rename (liftRen (liftRen ρ)))

def liftSub {n m : Nat} (σ : Fin n → Expr m) : Fin (n + 1) → Expr (m + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

def subst {n m : Nat} (σ : Fin n → Expr m) : Expr n → Expr m
  | .var i => σ i
  | .code c => .code c
  | .atom a => .atom a
  | .app f x => .app (f.subst σ) (x.subst σ)
  | .join f g => .join (f.subst σ) (g.subst σ)
  | .lam b => .lam (b.subst (liftSub σ))
  | .bind b => .bind (b.subst (liftSub (liftSub σ)))

def beta (b : Expr 1) (x : Expr 0) : Expr 0 :=
  b.subst (fun _ => x)

/-- Section is index zero and retraction is index one. -/
def openPair (b : Expr 2) (a : Nat) : Expr 0 :=
  b.subst (Fin.cases (.atom (.sec a)) (fun _ => .atom (.retract a)))

def round {n : Nat} (names : List Nat) : Expr n → Expr n
  | .atom (.rigid a) => if a ∈ names then .code .top else .atom (.rigid a)
  | .app f x => .app (f.round names) (x.round names)
  | .join f g => .join (f.round names) (g.round names)
  | .lam b => .lam (b.round names)
  | .bind b => .bind (b.round names)
  | .var i => .var i
  | .code c => .code c
  | .atom (.retract a) => .atom (.retract a)
  | .atom (.sec a) => .atom (.sec a)

end Expr

structure Head where
  binders : List Nat
  atom : Option Atom
  args : List (Expr 0)

def Head.top : Head := ⟨[], none, []⟩

def Head.withBinder (h : Head) (a : Nat) : Head := { h with binders := a :: h.binders }

def Head.matches (h : Head) (a : Nat) : Prop :=
  h.atom = some (.sec a) ∧ h.args.length = h.binders.length + 1

/-- Number of arguments required by a primitive combinator. -/
def arity : Code → Nat
  | .s | .compose => 3
  | .k | .j | .copy => 2
  | .ident => 1
  | _ => 0

mutual

/-- Head evaluation consumes a supply of names. An ABIND in function
position opens with the original pending stack, which cannot contain its
fresh names. A lambda with a pending argument takes beta immediately. -/
inductive Exposes : Nat → Expr 0 → List (Expr 0) → Nat → Head → Prop where
  | top {next args} : Exposes next (.code .top) args next .top
  | atom {next a args} (h : ∀ i, a = .retract i → args = []) :
      Exposes next (.atom a) args next ⟨[], some a, args⟩
  | app {next f x args last h} :
      Exposes next f (x :: args) last h → Exposes next (.app f x) args last h
  | codeApp {next f x args last h} :
      Exposes next (.code f) (.code x :: args) last h →
      Exposes next (.code (.app f x)) args last h
  | s {next f g x args last h} :
      Exposes next (.app (.app f x) (.app g x)) args last h →
      Exposes next (.code .s) (f :: g :: x :: args) last h
  | k {next x y args last h} :
      Exposes next x args last h → Exposes next (.code .k) (x :: y :: args) last h
  | i {next x args last h} :
      Exposes next x args last h → Exposes next (.code .ident) (x :: args) last h
  | b {next f g x args last h} :
      Exposes next (.app f (.app g x)) args last h →
      Exposes next (.code .compose) (f :: g :: x :: args) last h
  | w {next f x args last h} :
      Exposes next (.app (.app f x) x) args last h →
      Exposes next (.code .copy) (f :: x :: args) last h
  | jLeft {next x y args last h} :
      Exposes next x args last h → Exposes next (.code .j) (x :: y :: args) last h
  | jRight {next x y args last h} :
      Exposes next y args last h → Exposes next (.code .j) (x :: y :: args) last h
  | joinLeft {next x y args last h} :
      Exposes next x args last h → Exposes next (.join x y) args last h
  | joinRight {next x y args last h} :
      Exposes next y args last h → Exposes next (.join x y) args last h
  | etaCode {next c args last h} (short : args.length < arity c) :
      Exposes (next + 1) (.code c) (args ++ [.atom (.rigid next)]) last h →
      Exposes next (.code c) args last (h.withBinder next)
  | beta {next body x args last h} :
      Exposes next (body.beta x) args last h → Exposes next (.lam body) (x :: args) last h
  | lambda {next body last h} :
      Exposes (next + 1) (body.beta (.atom (.rigid next))) [] last h →
      Exposes next (.lam body) [] last (h.withBinder next)
  | bind {next body args last h} :
      Exposes (next + 1) (body.openPair next) args last h →
      Exposes next (.bind body) args last h
  | mismatch {next a x args last h} :
      Exposes next x [] last h → ¬ h.matches a →
      Exposes next (.atom (.retract a)) (x :: args) last .top
  | payload {next a x args mid last z payload fields h} :
      Exposes next x [] mid ⟨z, some (.sec a), payload :: fields⟩ →
      fields.length = z.length →
      Exposes mid (payload.round z) args last h →
      Exposes next (.atom (.retract a)) (x :: args) last h
  | forwarding {next a x args mid last z payload fields} {i : Nat} {arg : Expr 0} {name : Nat} :
      Exposes next x [] mid ⟨z, some (.sec a), payload :: fields⟩ →
      fields.length = z.length →
      fields[i]? = some arg → z[i]? = some name →
      BadForward mid (arg.round (z.filter (· != name))) name last →
      Exposes next (.atom (.retract a)) (x :: args) last .top

/-- A finite eta defect relative to one rigid variable. -/
inductive BadForward : Nat → Expr 0 → Nat → Nat → Prop where
  | mismatch {next t a last h} :
      Exposes next t [] last h →
      (h.atom ≠ some (.rigid a) ∨ h.args.length ≠ h.binders.length) →
      BadForward next t a last
  | field {next t a mid last h} {i : Nat} {arg : Expr 0} {name : Nat} :
      Exposes next t [] mid h →
      h.atom = some (.rigid a) → h.args.length = h.binders.length →
      h.args[i]? = some arg → h.binders[i]? = some name →
      BadForward mid (arg.round (h.binders.filter (· != name))) name last →
      BadForward next t a last

end

def Converges (next : Nat) (t : Expr 0) : Prop := ∃ last h, Exposes next t [] last h

end Hstar.GenericABind
