module

public import Hstar.Oracle.EnumRecursion
public import Hstar.Oracle.DataTerms
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Closed programs for the scanner and recursive body
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataEnum
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open DataTerms Generation DataPrograms ClosedLambda
local notation "S" => embed (Algebra.denote Term.s)
local notation "ap" => Behavior.app

def scanExpr : Expr (Fin 4) := v3 ⋆ (.const .s ⋆ (v2 ⋆ v0) ⋆ v1)

def scanTerm := Expr.closeFin scanExpr.bindFin.bindFin.bindFin.bindFin

theorem scan_at (d e p i : Completion) :
    app (app (scan d e) p) i = app d (app (app S (app e i)) p) := by
  rw [scan,comp_apply,Orbit.shift_at,guard_apply]

theorem scan_value (d e : Completion) : app (app (value scanTerm) d) e = scan d e := by
  apply ext_app
  intro p
  apply ext_app
  intro i
  rw [scan_at]
  unfold value
  approximate_completion
  change ap (ap (ap (ap (lam4 scanExpr) _) _) _) _ = _
  unfold scanExpr
  beta

def bodyExpr : Expr (Fin 5) :=
  v2 ⋆ (.const selectorTerm ⋆ v4 ⋆ (.const .s ⋆ (v3 ⋆ v0) ⋆ v1)) ⋆ v0

def bodyTerm := Expr.closeFin bodyExpr.bindFin.bindFin.bindFin.bindFin.bindFin

theorem body_at (d e f p i : Completion) :
    app (app (body d e f) p) i = app (app f (app (guard d) (app (app S (app e i)) p))) i := by
  rw [body,route_at,comp_apply]

theorem body_value (d e f : Completion) :
    app (app (app (value bodyTerm) d) e) f = body d e f := by
  apply ext_app
  intro p
  apply ext_app
  intro i
  rw [body_at]
  unfold value Generation.guard
  approximate_completion
  change ap (ap (ap (ap (ap (lam5 bodyExpr) _) _) _) _) _ = _
  unfold bodyExpr
  beta

end Hstar.Observation.Completion.DataEnum
