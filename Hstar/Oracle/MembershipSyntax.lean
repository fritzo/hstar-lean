module

public import Hstar.Oracle.SourceSyntax

/-! # First-order membership in a countable structure

The domain is the natural numbers. One set parameter supplies every
edge of the membership graph. This specifies the domain externally,
without imposing standardness on the model's own natural numbers.
-/

@[expose] public section
namespace Hstar.Membership
open Power (Base Var Ctx)
open Power.Base (num sets)
open Power.Source (Object)

inductive Formula : Nat → Type where
  | eq {n} : Fin n → Fin n → Formula n
  | mem {n} : Fin n → Fin n → Formula n
  | neg {n} : Formula n → Formula n
  | and {n} : Formula n → Formula n → Formula n
  | or {n} : Formula n → Formula n → Formula n
  | iff {n} : Formula n → Formula n → Formula n
  | imp {n} : Formula n → Formula n → Formula n
  | all {n} : Formula (n + 1) → Formula n
  | ex {n} : Formula (n + 1) → Formula n

universe u

abbrev Sentence := Formula 0
variable {n m : Nat}

def lift (r : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (r i).succ)

def Formula.rename {n m : Nat} (r : Fin n → Fin m) : Formula n → Formula m
  | .eq x y => .eq (r x) (r y)
  | .mem x y => .mem (r x) (r y)
  | .neg p => .neg (p.rename r)
  | .and p q => .and (p.rename r) (q.rename r)
  | .or p q => .or (p.rename r) (q.rename r)
  | .iff p q => .iff (p.rename r) (q.rename r)
  | .imp p q => .imp (p.rename r) (q.rename r)
  | .all p => .all (p.rename (lift r))
  | .ex p => .ex (p.rename (lift r))

def Formula.shift (p : Formula n) := p.rename Fin.succ
def Formula.fill (p : Formula (n + 1)) (i : Fin n) := p.rename (Fin.cases i id)

def Formula.trueAt {α : Type u} {n : Nat} (e : α → α → Prop) (v : Fin n → α) : Formula n → Prop
  | .eq x y => v x = v y
  | .mem x y => e (v x) (v y)
  | .neg p => ¬p.trueAt e v
  | .and p q => p.trueAt e v ∧ q.trueAt e v
  | .or p q => p.trueAt e v ∨ q.trueAt e v
  | .iff p q => p.trueAt e v ↔ q.trueAt e v
  | .imp p q => p.trueAt e v → q.trueAt e v
  | .all p => ∀ j : α, p.trueAt e (Fin.cases j v)
  | .ex p => ∃ j : α, p.trueAt e (Fin.cases j v)

def ctx : Nat → Ctx
  | 0 => [sets]
  | n + 1 => num :: ctx n

def edges : (n : Nat) → Var (ctx n) sets
  | 0 => .here
  | n + 1 => .there (edges n)

def slot : {n : Nat} → Fin n → Var (ctx n) num
  | 0, i => i.elim0
  | _ + 1, i => Fin.cases .here (fun j => .there (slot j)) i

theorem slot_zero : slot (0 : Fin (n + 1)) = .here := rfl
theorem slot_succ (i : Fin n) : slot i.succ = .there (slot i) := rfl

/-- A polynomial injection into the natural numbers, with no division. -/
def index (x y : Nat) := (x + y) * (x + y) + x

def decode (a : Nat → Prop) (x y : Nat) := a (index x y)
def encode (e : Nat → Nat → Prop) (k : Nat) := ∃ x y, index x y = k ∧ e x y

def key {Γ : Ctx} (x y : Object Γ num) : Object Γ num :=
  .add (.mul (.add x y) (.add x y)) x

def Formula.render {n : Nat} : Formula n → Power.Source.Formula (ctx n)
  | .eq x y => .eq (.var (slot x)) (.var (slot y))
  | .mem x y => .mem (key (.var (slot x)) (.var (slot y))) (.var (edges n))
  | .neg p => .neg p.render
  | .and p q => .and p.render q.render
  | .or p q => .or p.render q.render
  | .iff p q => .iff p.render q.render
  | .imp p q => .imp p.render q.render
  | .all p => .all num p.render
  | .ex p => .ex num p.render

end Hstar.Membership
