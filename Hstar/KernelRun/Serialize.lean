module

public import Hstar.KernelRun.Wire
public import Hstar.ClosedLambda
public import Hstar.LeastFixedPoint
public import Hstar.KernelQuote.Scalars
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.SetLike

/-! # Linear traversal from quoted trees to a binary machine tape -/

@[expose] public section
namespace Hstar.KernelRun

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open KernelQuote ClosedLambda
namespace Wire

def word := boolean.list.put

def cons (b : Bool) := Term.quotedNode ▹ Term.quoteTree (boolean.put b)

theorem cons_apply (b : Bool) (l : List Bool) :
    val (cons b) ◇ quoteTree (word l) = quoteTree (word (b :: l)) := rfl

/-- Prepend the left subtree to the right subtree and the old tail. -/
def branch := Expr.closeFin
  (.const (cons true) ⋆ (v3 ⋆ v1 ⋆ (v3 ⋆ v0 ⋆ v2))).bindFin.bindFin.bindFin.bindFin

def walk := Expr.closeFin
  (v1 ⋆ (.const (cons false) ⋆ v0) ⋆ (.const branch ⋆ v2 ⋆ v0)).bindFin.bindFin.bindFin

def writer := Term.leastFixedPoint ▹ walk

def tape := Expr.closeFin (.const writer ⋆ v0 ⋆ .const .k).bindFin

theorem branch_apply (r z x y : Behavior) : val branch ◇ r ◇ z ◇ x ◇ y =
    val (cons true) ◇ (r ◇ x ◇ (r ◇ y ◇ z)) := by
  simp only [branch,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

theorem walk_apply (r t z : Behavior) :
    val walk ◇ r ◇ t ◇ z = t ◇ (val (cons false) ◇ z) ◇ (val branch ◇ r ◇ z) := by
  simp only [walk,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

theorem writer_apply (x : QuotedTree) (l : List Bool) :
    val writer ◇ quoteTree x ◇ quoteTree (word l) = quoteTree (word (bits x ++ l)) := by
  have r : val writer = fixed (val walk) := leastFixedPoint_apply (val walk)
  induction x generalizing l with
  | leaf =>
    rw [r,fixed_unfold,walk_apply,quotedLeaf_apply,cons_apply]
    rfl
  | node a b i j =>
    rw [r,fixed_unfold,walk_apply,quoteTree_node_apply,branch_apply,← r,j,i,cons_apply]
    simp [bits]

theorem tape_apply (x : QuotedTree) :
    val tape ◇ quoteTree x = quoteTree (word (bits x)) := by
  have h (a : Behavior) : val tape ◇ a = val writer ◇ a ◇ quoteTree (word []) := by
    simp only [tape,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    rfl
  rw [h,writer_apply,List.append_nil]

end Wire

end Hstar.KernelRun
