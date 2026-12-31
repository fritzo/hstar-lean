module

public import Hstar.ClosedLambda
public import Hstar.LeastFixedPoint

/-! # A finite enumerator that keeps each candidate intact -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

namespace Generate

def send : Term := Expr.closeFin
  (v2 ⋆ (.const .quotedNode ⋆ v1 ⋆ v0)).bindFin.bindFin.bindFin

def cross : Term := Expr.closeFin
  (v2 ⋆ (.const send ⋆ v1 ⋆ v0)).bindFin.bindFin.bindFin

def grow : Term := Expr.closeFin
  (.const .j ⋆ (v0 ⋆ .const .k) ⋆ (v1 ⋆ (.const cross ⋆ v1 ⋆ v0))).bindFin.bindFin

def allTrees : Term := .leastFixedPoint ▹ grow

theorem send_apply (f a b : Behavior) :
    val send ◇ f ◇ a ◇ b = f ◇ quotedNode a b := by
  simp only [send, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem cross_apply (r f a : Behavior) :
    val cross ◇ r ◇ f ◇ a = r ◇ (val send ◇ f ◇ a) := by
  simp only [cross, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem grow_apply (r f : Behavior) :
    val grow ◇ r ◇ f = (f ◇ quoteTree .leaf) ⊔ (r ◇ (val cross ◇ r ◇ f)) := by
  rw [← j_apply]
  simp only [grow, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem denote_all : val allTrees = fixed (val grow) := leastFixedPoint_apply (val grow)

end Generate

end Hstar.KernelQuote
