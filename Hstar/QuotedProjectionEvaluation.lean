module

public import Hstar.ScopedExpr
public import Hstar.LeastFixedPoint

/-! # Direct interpretation of Scott-quoted finite projections

The interpreter returns the projection's semantic value, rather than an
expanded SKJ syntax tree. It is itself one finite closed SKJ term.
-/

@[expose] public section

namespace Hstar

namespace Expr

def projectionCases : List (Expr (Fin 4)) :=
  let a := .app (.var 3) (treeLeft (.var 0))
  let b := .app (.var 3) (treeRight (.var 0))
  [.const .bottom, .const .identity, .app (.app (.const .j) a) b,
   .app (.app (.const .b) (.app (.const .b) b)) (.app (.const .cb) a)]

def projectionBody : Expr (Fin 2) :=
  treeCase (.var 0) (.const .bottom) (natCases (.var 1) projectionCases (.const .bottom))

end Expr

namespace Term

def quotedProjectionStep : Term := Expr.projectionBody.bindFin.bindFin.closeFin

def quotedProjection : Term := .app .leastFixedPoint .quotedProjectionStep

end Term

namespace Observation.Behavior

def quotedProjection : Behavior := fixed (Algebra.denote .quotedProjectionStep)

theorem quotedProjectionStep_apply (rec code : Behavior) :
    app (app (Algebra.denote .quotedProjectionStep) rec) code =
      Algebra.eval (Fin.cases code (Fin.cases rec Fin.elim0)) Expr.projectionBody := by
  rw [Term.quotedProjectionStep, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply]

theorem quotedProjection_node (k : Nat) (payload : QuotedTree) :
    app quotedProjection (quoteTree (TreeCode.tag k payload)) =
      Algebra.eval (Fin.cases (quoteTree payload) (Fin.cases (quoteTree (TreeCode.nat k))
        (Fin.cases (quoteTree (TreeCode.tag k payload)) (Fin.cases quotedProjection Fin.elim0))))
        (Expr.projectionCases[k]?.getD (.const .bottom)) := by
  rw [show app quotedProjection _ = app (app (Algebra.denote .quotedProjectionStep) quotedProjection) _ from
    congrArg (fun f => app f (quoteTree (TreeCode.tag k payload))) (fixed_unfold _)]
  rw [quotedProjectionStep_apply, Expr.projectionBody,
    Expr.eval_treeCase_node _ _ _ _ (TreeCode.nat k) payload rfl,
    Expr.eval_natCases_nat _ _ _ _ k rfl]

theorem quotedProjection_correct (p : EtaProjection) :
    app quotedProjection (quoteTree (TreeCode.projection p)) = p.denote := by
  induction p with
  | bot =>
    rw [TreeCode.projection, quotedProjection_node]
    exact denote_bottom
  | identity => rw [TreeCode.projection, quotedProjection_node]; rfl
  | join a b ha hb =>
    rw [TreeCode.projection, quotedProjection_node]
    let env : Fin 4 → Behavior := Fin.cases (quoteTree (.node (TreeCode.projection a) (TreeCode.projection b)))
      (Fin.cases (quoteTree (TreeCode.nat 2))
        (Fin.cases (quoteTree (TreeCode.tag 2 (.node (TreeCode.projection a) (TreeCode.projection b))))
          (Fin.cases quotedProjection Fin.elim0)))
    have hl := Expr.eval_treeLeft_node (.var 0) env (TreeCode.projection a) (TreeCode.projection b) rfl
    have hr := Expr.eval_treeRight_node (.var 0) env (TreeCode.projection a) (TreeCode.projection b) rfl
    change Algebra.app (Algebra.app (Algebra.denote .j)
      (app quotedProjection (Algebra.eval env (Expr.treeLeft (.var 0)))))
      (app quotedProjection (Algebra.eval env (Expr.treeRight (.var 0)))) = _
    rw [hl, hr, ha, hb, Algebra.j_apply]
    rfl
  | arrow a b ha hb =>
    rw [TreeCode.projection, quotedProjection_node]
    let env : Fin 4 → Behavior := Fin.cases (quoteTree (.node (TreeCode.projection a) (TreeCode.projection b)))
      (Fin.cases (quoteTree (TreeCode.nat 3))
        (Fin.cases (quoteTree (TreeCode.tag 3 (.node (TreeCode.projection a) (TreeCode.projection b))))
          (Fin.cases quotedProjection Fin.elim0)))
    have hl := Expr.eval_treeLeft_node (.var 0) env (TreeCode.projection a) (TreeCode.projection b) rfl
    have hr := Expr.eval_treeRight_node (.var 0) env (TreeCode.projection a) (TreeCode.projection b) rfl
    change projectionArrow (app quotedProjection (Algebra.eval env (Expr.treeLeft (.var 0))))
      (app quotedProjection (Algebra.eval env (Expr.treeRight (.var 0)))) = _
    rw [hl, hr, ha, hb]
    rfl

theorem denote_quotedProjection : (Algebra.denote Term.quotedProjection : Behavior) = quotedProjection :=
  leastFixedPoint_apply _

end Observation.Behavior
end Hstar
