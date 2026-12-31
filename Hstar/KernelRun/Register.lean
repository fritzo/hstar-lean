module

public import Hstar.ClosedLambda

/-! # Compiling updates of an unbounded tree register -/

@[expose] public section
namespace Hstar.KernelRun

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open ClosedLambda

/-- All operands are evaluated in the same old state. -/
inductive Reg where
  | input
  | lit (t : QuotedTree)
  | pair (a b : Reg)
  | left (t : Reg)
  | right (t : Reg)
  | branch (test zero node : Reg)
  deriving Repr

def left : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node a _ => a

def right : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node _ b => b

namespace Reg

def get (x : QuotedTree) : Reg → QuotedTree
  | .input => x
  | .lit t => t
  | .pair a b => .node (get x a) (get x b)
  | .left t => KernelRun.left (get x t)
  | .right t => KernelRun.right (get x t)
  | .branch test zero node => if get x test = .leaf then get x zero else get x node

def lower : Reg → Expr (Fin 2)
  | .input => v0
  | .lit t => .const (Term.quoteTree t)
  | .pair a b => .const .quotedNode ⋆ lower a ⋆ lower b
  | .left t => Expr.treeCase (lower t) (.const .k) v1
  | .right t => Expr.treeCase (lower t) (.const .k) v0
  | .branch test zero node =>
    Expr.treeCase (lower test) (lower zero) ((lower node).rename fun i => i.succ.succ)

theorem reads (x : QuotedTree) (e : Fin 2 → Behavior) (h : e 0 = quoteTree x) (r : Reg) :
    Algebra.eval e r.lower = quoteTree (get x r) := by
  induction r with
  | input => exact h
  | lit => rfl
  | pair a b i j =>
    rw [lower,Algebra.eval,Algebra.eval,i,j]
    rfl
  | left t i =>
    rw [lower,get]
    cases k : get x t with
    | leaf => rw [k] at i; rw [Expr.eval_treeCase_leaf _ _ _ _ i]; rfl
    | node a b => rw [k] at i; rw [Expr.eval_treeCase_node _ _ _ _ a b i]; rfl
  | right t i =>
    rw [lower,get]
    cases k : get x t with
    | leaf => rw [k] at i; rw [Expr.eval_treeCase_leaf _ _ _ _ i]; rfl
    | node a b => rw [k] at i; rw [Expr.eval_treeCase_node _ _ _ _ a b i]; rfl
  | branch t z n i j k =>
    rw [lower,get]
    cases d : get x t with
    | leaf =>
      rw [d] at i
      rw [Expr.eval_treeCase_leaf _ _ _ _ i,ite_eq_left rfl,j]
    | node a b =>
      rw [d] at i
      rw [Expr.eval_treeCase_node _ _ _ _ a b i, Algebra.eval_rename,
        ite_eq_right (fun e => nomatch e)]
      exact k

end Reg

end Hstar.KernelRun
