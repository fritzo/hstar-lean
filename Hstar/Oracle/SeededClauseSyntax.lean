module

public import Hstar.Oracle.FiniteSequent

/-! # Unary Horn clauses with equality tests on programs

Ground proofs substitute finite terms and use an explicit conversion
relation. Their judgments agree with the least closed predicates on
the quotient whenever conversion presents its equality.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.UnaryHorn
open Reflection.Finite

inductive Premise (P : Type) where
  | fact : P → Expr ℕ → Premise P
  | eq : Expr ℕ → Expr ℕ → Premise P
  deriving Repr, DecidableEq

/-- The elements of `P` name unary predicates.
Every variable is universally quantified over programs. -/
structure Clause (P : Type) where
  inputs : List (Premise P)
  predicate : P
  output : Expr ℕ
  deriving Repr, DecidableEq

variable {P : Type} {a : Alphabet} {r : Term → Term → Prop} {rules : List (Clause P)}

inductive Proof (r : Term → Term → Prop) (rules : List (Clause P)) : P → Term → Prop where
  | fire {c} : c ∈ rules → ∀ σ : ℕ → Term,
      (∀ x y, .eq x y ∈ c.inputs → r (Expr.eval σ x) (Expr.eval σ y)) →
      (∀ k x, .fact k x ∈ c.inputs → Proof r rules k (Expr.eval σ x)) →
      Proof r rules c.predicate (Expr.eval σ c.output)
  | convert {k x y} : Proof r rules k x → r x y → Proof r rules k y

def read (ρ : ℕ → Program a) : Expr ℕ → Program a
  | .var i => ρ i
  | .const t => code a t
  | .app f x => ap (read ρ f) (read ρ x)

def Premise.Holds (holds : P → Program a → Prop) (ρ : ℕ → Program a) : Premise P → Prop
  | .fact k x => holds k (read ρ x)
  | .eq x y => read ρ x = read ρ y

def Clause.Step (c : Clause P) (holds : P → Program a → Prop) (ρ : ℕ → Program a) :=
  c.inputs.Forall (Premise.Holds holds ρ) → holds c.predicate (read ρ c.output)

def Closed (rules : List (Clause P)) (holds : P → Program a → Prop) :=
  ∀ c ∈ rules, ∀ ρ, c.Step holds ρ

def Least (rules : List (Clause P)) (k : P) (x : Program a) :=
  ∀ holds, Closed rules holds → holds k x

private theorem substitute (a : Alphabet) (σ : ℕ → Term) (x : Expr ℕ) :
    read (code a ∘ σ) x = code a (Expr.eval σ x) := by
  induction x with
  | var | const => rfl
  | app f t i j =>
    rw [read,i,j]
    rfl

variable (convert : ∀ x y, code a x = code a y ↔ r x y)
include convert

theorem Proof.sound {k : P} {x : Term} (h : Proof r rules k x) :
    Least rules k (code a x) := by
  intro holds closed
  induction h with
  | convert _ e ih => exact (convert _ _).mpr e ▸ ih
  | @fire c mem σ tests _ ih =>
    rw [← substitute]
    refine closed c mem (code a ∘ σ) (List.forall_iff_forall_mem.mpr ?_)
    rintro (⟨k,x⟩|⟨x,y⟩) h
    · rw [Premise.Holds,substitute]
      exact ih k x h
    rw [Premise.Holds,substitute,substitute]
    exact (convert _ _).mpr (tests x y h)

private theorem closed :
    Closed rules (fun k z => ∃ y, code a y = z ∧ Proof r rules k y) := by
  intro c mem ρ inputs
  obtain ⟨σ,rfl⟩ : ∃ σ, ρ = code a ∘ σ :=
    ⟨fun i => (ρ i).out, funext fun i => (Quotient.out_eq (ρ i)).symm⟩
  have d := List.forall_iff_forall_mem.mp inputs
  refine ⟨_, (substitute a σ c.output).symm, .fire mem σ ?_ ?_⟩
  · intro x y h
    have t := d (.eq x y) h
    rw [Premise.Holds,substitute,substitute] at t
    exact (convert _ _).mp t
  intro k x h
  obtain ⟨y,e,p⟩ := d (.fact k x) h
  exact p.convert ((convert _ _).mp (e.trans (substitute ..)))

theorem proof_iff (rules : List (Clause P)) (k : P) (x : Term) :
    Proof r rules k x ↔ Least rules k (code a x) := by
  refine ⟨Proof.sound convert,fun h => ?_⟩
  obtain ⟨y,e,d⟩ := h _ (closed convert)
  exact d.convert ((convert _ _).mp e)

end Hstar.Observation.Completion.Reflection.UnaryHorn
