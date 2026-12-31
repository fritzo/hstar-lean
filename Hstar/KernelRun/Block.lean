module

public import Hstar.KernelRun.Register
public import Hstar.LeastFixedPoint

/-! # Exact execution of one instruction on a shared tree -/

@[expose] public section
namespace Hstar.KernelRun

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open ClosedLambda

inductive Signal where
  | accept
  | reject
  | resume (state : QuotedTree)
  deriving DecidableEq, Repr

inductive Block where
  | accept
  | reject
  | jump (state : Reg)
  | branch (test : Reg) (zero node : Block)
  deriving Repr

def Signal.result (r : Behavior) : Signal → Behavior
  | .accept => val .identity
  | .reject => ⊥
  | .resume x => r ◇ quoteTree x

namespace Block

def step (x : QuotedTree) : Block → Signal
  | .accept => .accept
  | .reject => .reject
  | .jump z => .resume (Reg.get x z)
  | .branch t z n => if Reg.get x t = .leaf then step x z else step x n

def lower : Block → Expr (Fin 2)
  | .accept => .const .identity
  | .reject => .const .bottom
  | .jump z => v1 ⋆ z.lower
  | .branch t z n => Expr.treeCase t.lower (lower z) ((lower n).rename fun i => i.succ.succ)

def body (p : Block) : Term := Expr.closeFin p.lower.bindFin.bindFin

def program (p : Block) := Term.leastFixedPoint ▹ p.body

theorem lower_spec (x : QuotedTree) (e : Fin 2 → Behavior) (h : e 0 = quoteTree x)
    (p : Block) : Algebra.eval e p.lower = Signal.result (e 1) (step x p) := by
  induction p with
  | accept => rfl
  | reject => exact denote_bottom
  | jump z =>
    rw [lower,Algebra.eval,Reg.reads _ _ h]
    rfl
  | branch t z n i j =>
    rw [lower,step]
    have k := Reg.reads x e h t
    cases d : Reg.get x t with
    | leaf =>
      rw [d] at k
      rw [Expr.eval_treeCase_leaf _ _ _ _ k,ite_eq_left rfl,i]
    | node a b =>
      rw [d] at k
      rw [Expr.eval_treeCase_node _ _ _ _ a b k,Algebra.eval_rename,
        ite_eq_right (fun e => nomatch e)]
      exact j

theorem tick (p : Block) (r : Behavior) (x : QuotedTree) :
    val p.body ◇ r ◇ quoteTree x = Signal.result r (step x p) := by
  rw [body,Expr.denote_closeFin,Expr.eval_bindFin_apply,Expr.eval_bindFin_apply]
  exact lower_spec x _ rfl p

theorem runs (p : Block) : val p.program = fixed (val p.body) :=
  leastFixedPoint_apply (val p.body)

end Block

end Hstar.KernelRun
