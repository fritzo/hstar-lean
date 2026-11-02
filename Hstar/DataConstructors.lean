module

public import Hstar.ScopedExpr

/-!
# Shared Church data constructors

Finite SKJ definitions and application laws, independent of the casts which
recognize their inhabitants. PAIR and its laws are already in Combinators
and Algebra; F is K I, and CI x is the one-field tuple λf. f x.
No constructor implicitly casts its payload.
-/

@[expose] public section

namespace Hstar.Term

/-- CI = C I, the one-field Church tuple constructor. -/
def box : Term := .app .c .identity

def inl : Term := Expr.closeFin
  ((.app (.var 1) (.var 2) : Expr (Fin 3)).bindFin.bindFin.bindFin)

def inr : Term := Expr.closeFin
  ((.app (.var 0) (.var 2) : Expr (Fin 3)).bindFin.bindFin.bindFin)


end Hstar.Term

namespace Hstar.Observation.Behavior

/-- The one-field tuple CI x, with an arbitrary untyped payload x. -/
def box (x : Behavior) : Behavior := app (Algebra.denote .box) x

theorem box_apply (x f : Behavior) : app (box x) f = app f x := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .c)
    (Algebra.denote .identity)) x) f = _
  rw [Algebra.c_apply, Algebra.identity_apply]
  rfl

theorem box_identity (x : Behavior) : app (box x) (Algebra.denote .identity) = x := by
  rw [box_apply, identity_apply]

def falseSelector : Behavior := app (Algebra.denote .k) (Algebra.denote .identity)

theorem falseSelector_apply (x y : Behavior) : app (app falseSelector x) y = y := by
  rw [falseSelector, k_apply, identity_apply]


def inl (x : Behavior) : Behavior := app (Algebra.denote .inl) x
def inr (x : Behavior) : Behavior := app (Algebra.denote .inr) x


theorem inl_apply (a x y : Behavior) : app (app (inl a) x) y = app x a := by
  simp only [inl, Term.inl, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem inr_apply (a x y : Behavior) : app (app (inr a) x) y = app y a := by
  simp only [inr, Term.inr, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  rfl


end Hstar.Observation.Behavior
