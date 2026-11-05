module

public import Hstar.QuotedTree
public import Hstar.LeastFixedPoint
import Mathlib.Tactic.Widget.Calc

/-!
# A finite SKJ interpreter for quoted finite SKJ syntax

The quote uses the already checked binary-tree constructors. Correctness
holds for every finite source term, including derived BOT and TOP terms.
This interpreter will evaluate the code returned by the pair checker.
-/

@[expose] public section

namespace Hstar

namespace Term

def syntaxTree : Term → QuotedTree
  | .s => .leaf
  | .k => .node .leaf .leaf
  | .j => .node .leaf (.node .leaf .leaf)
  | .app f x => .node (.node f.syntaxTree x.syntaxTree) .leaf

def quotedEvalPair : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app (.app (.var (some (some none))) (.var (some none)))
    (.app (.var (some (some none))) (.var none))))))

def quotedEvalNode : Term :=
  let body : Expr (Option (Option (Option Empty))) :=
    .app
      (.app (.var (some none))
        (.app (.app (.var none) (.const .k)) (.const (.app .k (.app .k .j)))))
      (.app (.const .quotedEvalPair) (.var (some (some none))))
  Expr.close body.abstract.abstract.abstract

def quotedEvalStep : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.app (.var none) (.const .s))
    (.app (.const .quotedEvalNode) (.var (some none))))))

def quotedEval : Term := .app .leastFixedPoint .quotedEvalStep

end Term

namespace Observation.Behavior

def quotedEval : Behavior := fixed (Algebra.denote .quotedEvalStep)

theorem quotedEvalPair_apply (rec f x : Behavior) :
    app (app (app (Algebra.denote .quotedEvalPair) rec) f) x = app (app rec f) (app rec x) := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote Term.quotedEvalPair) rec) f) x = _
  simp only [Term.quotedEvalPair, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval, Algebra.extend]
  rfl

theorem quotedEvalNode_apply (rec left right : Behavior) :
    app (app (app (Algebra.denote .quotedEvalNode) rec) left) right =
      app (app left (app (app right (Algebra.denote .k)) (Algebra.denote (.app .k (.app .k .j)))))
        (app (Algebra.denote .quotedEvalPair) rec) := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote Term.quotedEvalNode) rec) left) right = _
  simp only [Term.quotedEvalNode, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval, Algebra.extend]
  rfl

theorem quotedEvalStep_apply (rec tree : Behavior) :
    app (app (Algebra.denote .quotedEvalStep) rec) tree =
      app (app tree (Algebra.denote .s)) (app (Algebra.denote .quotedEvalNode) rec) := by
  change Algebra.app (Algebra.app (Algebra.denote Term.quotedEvalStep) rec) tree = _
  simp only [Term.quotedEvalStep, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval, Algebra.extend]
  rfl

theorem quotedEval_apply (tree : Behavior) :
    app quotedEval tree = app (app tree (Algebra.denote .s)) (app (Algebra.denote .quotedEvalNode) quotedEval) := by
  calc
    app quotedEval tree = app (app (Algebra.denote .quotedEvalStep) quotedEval) tree :=
      congrArg (fun f => app f tree) (fixed_unfold _)
    _ = _ := quotedEvalStep_apply _ _

theorem quotedEval_syntaxTree (t : Term) :
    app quotedEval (quoteTree t.syntaxTree) = (Algebra.denote t : Behavior) := by
  induction t with
  | s => rw [Term.syntaxTree, quotedEval_apply, quotedLeaf_apply]
  | k =>
    rw [Term.syntaxTree, quotedEval_apply, quoteTree_node, quotedNode_apply, quotedEvalNode_apply,
      quotedLeaf_apply, quotedLeaf_apply]
  | j =>
    rw [Term.syntaxTree, quotedEval_apply, quoteTree_node, quotedNode_apply, quotedEvalNode_apply,
      quotedLeaf_apply, quoteTree_node, quotedNode_apply]
    change Algebra.app (Algebra.app
      (Algebra.app (Algebra.denote .k : Behavior) (Algebra.app (Algebra.denote .k) (Algebra.denote .j))) _) _ = _
    rw [Algebra.k_apply, Algebra.k_apply]
  | app f x hf hx =>
    rw [Term.syntaxTree, quotedEval_apply, quoteTree_node, quotedNode_apply, quotedEvalNode_apply,
      quoteTree_node, quotedNode_apply, quotedEvalPair_apply, hf, hx]
    rfl

theorem denote_quotedEval : (Algebra.denote Term.quotedEval : Behavior) = quotedEval := by
  change app (Algebra.denote .leastFixedPoint) (Algebra.denote .quotedEvalStep) = _
  exact leastFixedPoint_apply _

theorem quotedEval_correct (t : Term) :
    app (Algebra.denote Term.quotedEval) (Algebra.denote (Term.quoteTree t.syntaxTree)) =
      (Algebra.denote t : Behavior) := by
  rw [denote_quotedEval]
  exact quotedEval_syntaxTree t

end Observation.Behavior
end Hstar
