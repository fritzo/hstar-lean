module

public import Hstar.Oracle.PowerSyntax

/-! # The language of second-order arithmetic

This is the signature in Stephen G. Simpson, *Subsystems of Second Order
Arithmetic*, second edition, Definition I.2.1. In particular one is primitive,
successor is addition of one, and the only terms of set sort are variables.
The two grammars share typed variables with `Power`.
-/

@[expose] public section
namespace Hstar.Power.Source
open Base

inductive Object : Ctx → Base → Type where
  | var {Γ : Ctx} {s : Base} : Var Γ s → Object Γ s
  | zero {Γ : Ctx} : Object Γ num
  | one {Γ : Ctx} : Object Γ num
  | add {Γ : Ctx} : Object Γ num → Object Γ num → Object Γ num
  | mul {Γ : Ctx} : Object Γ num → Object Γ num → Object Γ num

inductive Formula : Ctx → Type where
  | eq {Γ : Ctx} : Object Γ num → Object Γ num → Formula Γ
  | lt {Γ : Ctx} : Object Γ num → Object Γ num → Formula Γ
  | mem {Γ : Ctx} : Object Γ num → Object Γ sets → Formula Γ
  | neg {Γ : Ctx} : Formula Γ → Formula Γ
  | and {Γ : Ctx} : Formula Γ → Formula Γ → Formula Γ
  | or {Γ : Ctx} : Formula Γ → Formula Γ → Formula Γ
  | imp {Γ : Ctx} : Formula Γ → Formula Γ → Formula Γ
  | iff {Γ : Ctx} : Formula Γ → Formula Γ → Formula Γ
  | all {Γ : Ctx} (s : Base) : Formula (s :: Γ) → Formula Γ
  | ex {Γ : Ctx} (s : Base) : Formula (s :: Γ) → Formula Γ

variable {Γ Δ : Ctx} {s : Base}

def Object.rename {s : Base} (r : Ren Γ Δ) : Object Γ s → Object Δ s
  | .var i => .var (r i)
  | .zero => .zero
  | .one => .one
  | .add a b => .add (a.rename r) (b.rename r)
  | .mul a b => .mul (a.rename r) (b.rename r)

def Formula.rename {Γ Δ : Ctx} (r : Ren Γ Δ) : Formula Γ → Formula Δ
  | .eq a b => .eq (a.rename r) (b.rename r)
  | .lt a b => .lt (a.rename r) (b.rename r)
  | .mem a b => .mem (a.rename r) (b.rename r)
  | .neg p => .neg (p.rename r)
  | .and p q => .and (p.rename r) (q.rename r)
  | .or p q => .or (p.rename r) (q.rename r)
  | .imp p q => .imp (p.rename r) (q.rename r)
  | .iff p q => .iff (p.rename r) (q.rename r)
  | .all t p => .all t (p.rename (upRen t r))
  | .ex t p => .ex t (p.rename (upRen t r))

theorem Object.rename_id (a : Object Γ s) : a.rename (fun i => i) = a := by
  induction a <;> simp only [rename, *]

theorem Formula.rename_id (p : Formula Γ) : p.rename (fun i => i) = p := by
  have liftId {Γ : Ctx} (t : Base) :
      @upRen Γ Γ t (fun i => i) = (fun {_} i => i) := by
    funext u i
    cases i <;> rfl
  induction p <;> simp only [rename, Object.rename_id, *]

def Formula.shift (s : Base) (p : Formula Γ) : Formula (s :: Γ) := p.rename (fun i => .there i)

abbrev Subst (Γ Δ : Ctx) := ∀ {s}, Var Γ s → Object Δ s

def Subst.lift (t : Base) (σ : Subst Γ Δ) : Subst (t :: Γ) (t :: Δ)
  | _, .here => .var .here
  | _, .there i => (σ i).rename (fun j => .there j)

def Object.substitute {s : Base} (σ : Subst Γ Δ) : Object Γ s → Object Δ s
  | .var i => σ i
  | .zero => .zero
  | .one => .one
  | .add a b => .add (a.substitute σ) (b.substitute σ)
  | .mul a b => .mul (a.substitute σ) (b.substitute σ)

def Formula.substitute {Γ Δ : Ctx} (σ : Subst Γ Δ) : Formula Γ → Formula Δ
  | .eq a b => .eq (a.substitute σ) (b.substitute σ)
  | .lt a b => .lt (a.substitute σ) (b.substitute σ)
  | .mem a b => .mem (a.substitute σ) (b.substitute σ)
  | .neg p => .neg (p.substitute σ)
  | .and p q => .and (p.substitute σ) (q.substitute σ)
  | .or p q => .or (p.substitute σ) (q.substitute σ)
  | .imp p q => .imp (p.substitute σ) (q.substitute σ)
  | .iff p q => .iff (p.substitute σ) (q.substitute σ)
  | .all t p => .all t (p.substitute (Subst.lift t σ))
  | .ex t p => .ex t (p.substitute (Subst.lift t σ))

def Subst.first (a : Object Γ s) : Subst (s :: Γ) Γ
  | _, .here => a
  | _, .there i => .var i

def Formula.fill (b : Formula (s :: Γ)) (a : Object Γ s) : Formula Γ :=
  b.substitute (Subst.first a)

/-- Bind each parameter, starting with the first slot. -/
def Formula.close : {Γ : Ctx} → Formula Γ → Formula []
  | [], p => p
  | s :: _, p => close (.all s p)

def Object.value {s : Base} (ρ : Env Γ) : Object Γ s → Val s
  | .var i => ρ i
  | .zero => (0 : Nat)
  | .one => (1 : Nat)
  | .add a b => Nat.add (a.value ρ) (b.value ρ)
  | .mul a b => Nat.mul (a.value ρ) (b.value ρ)

/-- The intended structure has all subsets of the natural numbers. -/
def Formula.trueAt {Γ : Ctx} (ρ : Env Γ) : Formula Γ → Prop
  | .eq a b => a.value ρ = b.value ρ
  | .lt a b => (a.value ρ : Nat) < b.value ρ
  | .mem a b => (b.value ρ : Nat → Prop) (a.value ρ)
  | .neg p => ¬p.trueAt ρ
  | .and p q => p.trueAt ρ ∧ q.trueAt ρ
  | .or p q => p.trueAt ρ ∨ q.trueAt ρ
  | .imp p q => p.trueAt ρ → q.trueAt ρ
  | .iff p q => p.trueAt ρ ↔ q.trueAt ρ
  | .all t p => ∀ x : Val t, p.trueAt (push ρ x)
  | .ex t p => ∃ x : Val t, p.trueAt (push ρ x)

end Hstar.Power.Source
