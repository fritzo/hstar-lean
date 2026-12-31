module

public import Hstar.KernelRun.Register
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.SetLike

/-! # A tree presentation of finite Horn rules -/

@[expose] public section
namespace Hstar.KernelRun

namespace Reg

/-- Replace the whole input register by a selected part of a larger state. -/
def atInput (z : Reg) : Reg → Reg
  | .input => z
  | .lit t => .lit t
  | .pair a b => .pair (atInput z a) (atInput z b)
  | .left a => .left (atInput z a)
  | .right a => .right (atInput z a)
  | .branch a b c => .branch (atInput z a) (atInput z b) (atInput z c)

theorem atInput_spec (x : QuotedTree) (z r : Reg) :
    get x (atInput z r) = get (get x z) r := by
  induction r <;> simp_all [atInput,get]

end Reg

namespace Horn

/-- An arbitrary tree supplies a shared substitution. Both sides use it. -/
structure Clause where
  inputs : List Reg
  output : Reg
  deriving Repr

abbrev Theory := List Clause

inductive Derives (s : Theory) : QuotedTree → Prop where
  | fire {c : Clause} (i : c ∈ s) (x : QuotedTree)
      (h : ∀ r ∈ c.inputs, Derives s (Reg.get x r)) : Derives s (Reg.get x c.output)

inductive Task where
  | prove (goal : QuotedTree)
  | same (a b : QuotedTree)
  deriving Repr

def Task.Good (s : Theory) : Task → Prop
  | .prove g => Derives s g
  | .same a b => a = b

def Task.code : Task → QuotedTree
  | .prove g => .node .leaf g
  | .same a b => .node (.node a b) .leaf

def stack : List Task → QuotedTree
  | [] => .leaf
  | h :: t => .node h.code (stack t)

def state (l : List Task) (w : QuotedTree) := QuotedTree.node (stack l) w

def requests (c : Clause) (x : QuotedTree) :=
  c.inputs.map fun r => Task.prove (Reg.get x r)

def expand (c : Clause) (g x : QuotedTree) (l : List Task) :=
  Task.same g (Reg.get x c.output) :: requests c x ++ l

def number : QuotedTree → Nat
  | .leaf => 0
  | .node _ b => number b + 1

theorem number_nat (n : Nat) : number (TreeCode.nat n) = n := by
  induction n <;> simp_all [number,TreeCode.nat]

/-- An instruction chooses one clause and provides its substitution. -/
def push (n : Nat) (x w : QuotedTree) := QuotedTree.node (.node (TreeCode.nat n) x) w

end Horn

end Hstar.KernelRun
