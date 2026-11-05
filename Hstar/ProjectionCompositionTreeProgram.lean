module

public import Hstar.ProjectionComposition
public import Hstar.TreeCode
public import Hstar.TreeDispatch
import Hstar.TreeParserBuilders

/-!
# Computing finite projection composition on quoted syntax

The recursive calls follow the checked source algorithm, including reversed
domain composition for two arrows. Inputs are canonical projection codes.
-/

@[expose] public section

namespace Hstar.TreeExpr

def composeLeftJoin : TreeExpr 5 :=
  .branch (.var 0) .leaf (.node (.literal (TreeCode.nat 2)) (.node
    (.recur (.node (.var 1) (.var 4))) (.recur (.node (.var 0) (.var 4)))))

def composeRightJoin : TreeExpr 7 :=
  .branch (.var 0) .leaf (.node (.literal (TreeCode.nat 2)) (.node
    (.recur (.node (.var 7) (.var 1))) (.recur (.node (.var 7) (.var 0)))))

def composeArrows : TreeExpr 7 :=
  .branch (.var 0) .leaf (.node (.literal (TreeCode.nat 3)) (.node
    (.recur (.node (.var 1) (left (.var 4))))
    (.recur (.node (right (.var 4)) (.var 0)))))

def composeArrow : TreeExpr 5 :=
  .branch (.var 2) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .literal (TreeCode.projection .bot)),
     (TreeCode.nat 1, .var 5),
     (TreeCode.nat 2, composeRightJoin), (TreeCode.nat 3, composeArrows)])

def projectionComposeProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .literal (TreeCode.projection .bot)),
     (TreeCode.nat 1, .var 2),
     (TreeCode.nat 2, composeLeftJoin), (TreeCode.nat 3, composeArrow)]))

theorem projectionComposeProgram_executes (p q : EtaProjection) :
    Eval projectionComposeProgram (fun _ => .node (TreeCode.projection p) (TreeCode.projection q))
      projectionComposeProgram (TreeCode.projection (p.compose q)) :=
  match p, q with
  | .bot, q => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    rw [EtaProjection.compose]
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.projection .bot)) (by rfl) (.literal _ _)
  | .identity, q => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    rw [EtaProjection.compose]
    exact Eval.dispatch_lookup (.var _ _) (selected := .var 2) (by rfl) (.var _ _)
  | .join a b, q => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    rw [EtaProjection.compose]
    apply Eval.dispatch_lookup (.var _ _) (selected := composeLeftJoin) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact .node (.literal _ _) (.node
      (.recur (.node (.var _ _) (.var _ _)) (projectionComposeProgram_executes a q))
      (.recur (.node (.var _ _) (.var _ _)) (projectionComposeProgram_executes b q)))
  | .arrow a b, .bot => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    rw [EtaProjection.compose]
    apply Eval.dispatch_lookup (.var _ _) (selected := composeArrow) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.projection .bot)) (by rfl) (.literal _ _)
  | .arrow a b, .identity => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    rw [EtaProjection.compose]
    apply Eval.dispatch_lookup (.var _ _) (selected := composeArrow) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .var 5) (by rfl) (.var _ _)
  | .arrow a b, .join c d => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    rw [EtaProjection.compose]
    apply Eval.dispatch_lookup (.var _ _) (selected := composeArrow) (by rfl)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := composeRightJoin) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact .node (.literal _ _) (.node
      (.recur (.node (.var _ _) (.var _ _)) (projectionComposeProgram_executes (.arrow a b) c))
      (.recur (.node (.var _ _) (.var _ _)) (projectionComposeProgram_executes (.arrow a b) d)))
  | .arrow a b, .arrow c d => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    rw [EtaProjection.compose]
    apply Eval.dispatch_lookup (.var _ _) (selected := composeArrow) (by rfl)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := composeArrows) (by rfl)
    apply Eval.branchNode (.var _ _)
    exact .node (.literal _ _) (.node
      (.recur (.node (.var _ _) (.first (.var _ _))) (projectionComposeProgram_executes c a))
      (.recur (.node (.second (.var _ _)) (.var _ _)) (projectionComposeProgram_executes b d)))
termination_by sizeOf p + sizeOf q
decreasing_by all_goals simp_wf; omega

end Hstar.TreeExpr
