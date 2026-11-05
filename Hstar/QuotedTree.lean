module

public import Hstar.Behavior
public import Mathlib.Tactic.ToAdditive

/-!
# Quoted finite binary trees

Scott constructors retain each quoted tree as one finite data value. They
use only SKJ. Joins will occur in the callback enumerator, outside those
data values, so independent choices cannot mix the fields of one quote.
-/

@[expose] public section

namespace Hstar

inductive QuotedTree where
  | leaf
  | node (left right : QuotedTree)
  deriving DecidableEq, Repr

namespace Term

def quotedNode : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract (Expr.abstract
  (.app (.app (.var none) (.var (some (some (some none))))) (.var (some (some none))))))))

def quoteTree : QuotedTree → Term
  | .leaf => .k
  | .node a b => .app (.app .quotedNode (quoteTree a)) (quoteTree b)

end Term

namespace Observation.Behavior

local infixl:70 " ⬝ " => Observation.Behavior.app

def quotedNode (a b : Behavior) : Behavior := app (app (Algebra.denote .quotedNode) a) b

def quoteTree (t : QuotedTree) : Behavior := Algebra.denote (Term.quoteTree t)

theorem quotedLeaf_apply (z node : Behavior) :
    quoteTree .leaf ⬝ z ⬝ node = z := Algebra.k_apply _ _

theorem quotedNode_apply (a b z node : Behavior) :
    quotedNode a b ⬝ z ⬝ node = node ⬝ a ⬝ b := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.app
    (Algebra.denote Term.quotedNode) a) b) z) node = _
  simp only [Term.quotedNode, Algebra.denote_close, Algebra.abstract_apply,
    Algebra.eval, Algebra.extend]
  rfl

theorem quoteTree_node (a b : QuotedTree) :
    quoteTree (.node a b) = quotedNode (quoteTree a) (quoteTree b) := rfl

theorem quoteTree_node_apply (a b : QuotedTree) (z node : Behavior) :
    quoteTree (.node a b) ⬝ z ⬝ node = node ⬝ quoteTree a ⬝ quoteTree b :=
  quotedNode_apply _ _ _ _

end Observation.Behavior
end Hstar
