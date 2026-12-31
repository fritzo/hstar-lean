module

public import Hstar.KernelRun.Clauses
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.SetLike

/-! # Substitution and total raw decoding for open combinator terms -/

@[expose] public section
namespace Hstar.KernelRun

open Horn
local infixl:70 " ▹ " => Term.app

namespace Native

/-- An application is a pair with a nonempty first field and an empty second field. -/
def applyCode (f x : QuotedTree) := QuotedTree.node (.node f x) .leaf

def code : Term → QuotedTree
  | .s => .leaf
  | .k => .node .leaf .leaf
  | .j => .node .leaf (.node .leaf .leaf)
  | .app f x => applyCode (code f) (code x)

def param (i : Nat) : QuotedTree := .node (.node .leaf .leaf) (.node (TreeCode.nat i) .leaf)

/-- Even a malformed substitution denotes terms. No parsing assumption enters soundness. -/
def read (σ : Nat → Term) : QuotedTree → Term
  | .leaf => .s
  | .node .leaf .leaf => .k
  | .node .leaf (.node ..) => .j
  | .node (.node f x) .leaf => read σ f ▹ read σ x
  | .node (.node ..) (.node i _) => σ (number i)

theorem read_code (σ : Nat → Term) (x : Term) : read σ (code x) = x := by
  induction x <;> simp_all [code,applyCode,read]

theorem read_param (σ : Nat → Term) (i : Nat) : read σ (param i) = σ i := by
  rw [param,read,number_nat]

def slot : Nat → Reg
  | 0 => Reg.input.left
  | i+1 => Reg.atInput Reg.input.right (slot i)

def pack : Nat → (Nat → QuotedTree) → QuotedTree
  | 0, _ => .leaf
  | n+1, f => .node (f 0) (pack n (fun i => f (i+1)))

theorem slot_pack (f : Nat → QuotedTree) {i n : Nat} (h : i < n) :
    Reg.get (pack n f) (slot i) = f i := by
  induction i generalizing f n with
  | zero => cases n with
    | zero => exact (Nat.lt_irrefl _ h).elim
    | succ n => rfl
  | succ i ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ n =>
      rw [slot,Reg.atInput_spec]
      exact ih (fun i => f (i+1)) (Nat.lt_of_succ_lt_succ h)

abbrev Open := Expr Nat

def lower : Open → Reg
  | .var i => slot i
  | .const t => .lit (code t)
  | .app f x => .pair (.pair (lower f) (lower x)) (.lit .leaf)

def assignment (σ : Nat → Term) (d : QuotedTree) (i : Nat) :=
  read σ (Reg.get d (slot i))

theorem read_lower (σ : Nat → Term) (d : QuotedTree) (e : Open) :
    read σ (Reg.get d (lower e)) = e.eval (assignment σ d) := by
  induction e with
  | var => rfl
  | const => exact read_code ..
  | app f x i j => simp only [lower,Reg.get,read,Expr.eval,i,j]

def size : Open → Nat
  | .var i => i+1
  | .const _ => 0
  | .app f x => max (size f) (size x)

theorem lower_pack (σ : Nat → Term) (e : Open) {n : Nat} (h : size e ≤ n) :
    Reg.get (pack n (code ∘ σ)) (lower e) = code (e.eval σ) := by
  induction e with
  | var i => exact slot_pack _ h
  | const => rfl
  | app f x i j =>
    obtain ⟨a,b⟩ := max_le_iff.mp h
    simp only [lower,Reg.get,i a,j b,Expr.eval,code,applyCode]

end Native

end Hstar.KernelRun
