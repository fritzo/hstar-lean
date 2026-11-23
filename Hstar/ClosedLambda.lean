module

public import Hstar.ScopedExpr

/-!
# Closed lambdas over behaviors

A small notation for writing SKJ programs. Every behavior is closed, so it can be
used as a constant, and `lam1` to `lam6` bind arguments by de Bruijn index:
`v0` is the last argument. The `beta` tactic reduces a saturated lambda.
-/

@[expose] public noncomputable section

namespace Hstar.ClosedLambda

open Observation Observation.Behavior

/-- A closed term denoting `b`. -/
def termOf (b : Behavior) : Term := Classical.choose (exists_term b)

theorem denote_termOf (b : Behavior) : Algebra.denote (termOf b) = b :=
  Classical.choose_spec (exists_term b)

/-- A behavior used as a constant inside a lambda. -/
def cst {α : Type} (b : Behavior) : Expr α := .const (termOf b)

@[simp] theorem eval_cst {α : Type} (env : α → Behavior) (b : Behavior) :
    Algebra.eval env (cst b) = b :=
  denote_termOf b

def lam1 (e : Expr (Fin 1)) : Behavior := Algebra.denote (Expr.closeFin e.bindFin)
def lam2 (e : Expr (Fin 2)) : Behavior := Algebra.denote (Expr.closeFin e.bindFin.bindFin)
def lam3 (e : Expr (Fin 3)) : Behavior :=
  Algebra.denote (Expr.closeFin e.bindFin.bindFin.bindFin)
def lam4 (e : Expr (Fin 4)) : Behavior :=
  Algebra.denote (Expr.closeFin e.bindFin.bindFin.bindFin.bindFin)
def lam5 (e : Expr (Fin 5)) : Behavior :=
  Algebra.denote (Expr.closeFin e.bindFin.bindFin.bindFin.bindFin.bindFin)

def lam6 (e : Expr (Fin 6)) : Behavior :=
  Algebra.denote (Expr.closeFin e.bindFin.bindFin.bindFin.bindFin.bindFin.bindFin)

theorem lam1_apply (e : Expr (Fin 1)) (x : Behavior) :
    app (lam1 e) x = Algebra.eval (Fin.cases x Fin.elim0) e := by
  rw [lam1, Expr.denote_closeFin, Expr.eval_bindFin_apply]

theorem lam2_apply (e : Expr (Fin 2)) (x y : Behavior) :
    app (app (lam2 e) x) y = Algebra.eval (Fin.cases y (Fin.cases x Fin.elim0)) e := by
  rw [lam2, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply]

theorem lam3_apply (e : Expr (Fin 3)) (x y z : Behavior) :
    app (app (app (lam3 e) x) y) z =
      Algebra.eval (Fin.cases z (Fin.cases y (Fin.cases x Fin.elim0))) e := by
  rw [lam3, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply,
    Expr.eval_bindFin_apply]

theorem lam4_apply (e : Expr (Fin 4)) (x y z w : Behavior) :
    app (app (app (app (lam4 e) x) y) z) w =
      Algebra.eval (Fin.cases w (Fin.cases z (Fin.cases y (Fin.cases x Fin.elim0)))) e := by
  rw [lam4, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply,
    Expr.eval_bindFin_apply, Expr.eval_bindFin_apply]

theorem lam5_apply (e : Expr (Fin 5)) (x y z w u : Behavior) :
    app (app (app (app (app (lam5 e) x) y) z) w) u =
      Algebra.eval
        (Fin.cases u (Fin.cases w (Fin.cases z (Fin.cases y (Fin.cases x Fin.elim0))))) e := by
  rw [lam5, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply,
    Expr.eval_bindFin_apply, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply]

theorem lam6_apply (e : Expr (Fin 6)) (x y z w u t : Behavior) :
    app (app (app (app (app (app (lam6 e) x) y) z) w) u) t =
      Algebra.eval
        (Fin.cases t (Fin.cases u (Fin.cases w (Fin.cases z (Fin.cases y
          (Fin.cases x Fin.elim0)))))) e := by
  rw [lam6, Expr.denote_closeFin, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply,
    Expr.eval_bindFin_apply, Expr.eval_bindFin_apply, Expr.eval_bindFin_apply,
    Expr.eval_bindFin_apply]

scoped infixl:75 " ⋆ " => Expr.app
scoped notation "v0" => Expr.var 0
scoped notation "v1" => Expr.var 1
scoped notation "v2" => Expr.var 2
scoped notation "v3" => Expr.var 3
scoped notation "v4" => Expr.var 4
scoped notation "v5" => Expr.var 5

/-- Beta-reduces a closed lambda. -/
macro "beta" : tactic => `(tactic|
  (simp only [Hstar.ClosedLambda.lam1_apply, Hstar.ClosedLambda.lam2_apply,
      Hstar.ClosedLambda.lam3_apply, Hstar.ClosedLambda.lam4_apply,
      Hstar.ClosedLambda.lam5_apply, Hstar.ClosedLambda.lam6_apply, Algebra.eval, Hstar.ClosedLambda.eval_cst]
   <;> try rfl))

end Hstar.ClosedLambda
