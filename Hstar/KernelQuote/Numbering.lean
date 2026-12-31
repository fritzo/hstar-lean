module

public import Hstar.ConvergenceUndecidable

/-! # A program reading the number of its own structural input -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open PartrecCompiler
noncomputable section
namespace Numbering

/-- The numerical convention is used only inside a computability proof. -/
def applyCode := lam2
  (.const .inr ⋆ (.const .inr ⋆ (.const .inr ⋆ (cst pairC ⋆ v1 ⋆ v0))))

theorem apply_num (f x : Term) :
    applyCode ◇ num (encodeTerm f) ◇ num (encodeTerm x) = num (encodeTerm (f ▹ x)) := by
  have h (a b : Behavior) : applyCode ◇ a ◇ b =
      val .inr ◇ (val .inr ◇ (val .inr ◇ (pairC ◇ a ◇ b))) := by
    unfold applyCode
    beta
  rw [h,pair_num]
  rfl

def branch := lam3 (cst applyCode ⋆
  (cst applyCode ⋆ cst (num (encodeTerm .quotedNode)) ⋆ (v2 ⋆ v1)) ⋆ (v2 ⋆ v0))
def step := lam2 (v0 ⋆ cst (num (encodeTerm .k)) ⋆ (cst branch ⋆ v1))
def read := fixed step

theorem step_apply (r t : Behavior) :
    step ◇ r ◇ t = t ◇ num (encodeTerm .k) ◇ (branch ◇ r) := by
  unfold step
  beta

theorem branch_apply (r a b : Behavior) :
    branch ◇ r ◇ a ◇ b =
      applyCode ◇ (applyCode ◇ num (encodeTerm .quotedNode) ◇ (r ◇ a)) ◇ (r ◇ b) := by
  unfold branch
  beta

theorem read_tree (t : QuotedTree) :
    read ◇ quoteTree t = num (encodeTerm (Term.quoteTree t)) := by
  induction t with
  | leaf => rw [read,fixed_unfold,step_apply,quotedLeaf_apply]; rfl
  | node a b ha hb =>
    rw [read,fixed_unfold,step_apply,quoteTree_node_apply,branch_apply,← read,
      ha,hb,apply_num,apply_num]
    rfl

end Numbering
end

end Hstar.KernelQuote
