module

public import Hstar.Bool
public import Hstar.Box
public import Hstar.Maybe
public import Hstar.Prod
public import Hstar.Sum

/-!
# Checked boundaries for basic type generalization

The narrowed casts merge payloads or reject ambiguity. Unlike the raw
polynomial casts, they do not preserve binary joins. The box example
distinguishes a choice of boxes from a box containing a choice. The product
example uses a nonlinear handler to distinguish a correlated pair join from the
pair of its joined projections.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

/-- A Boolean handler accepting the cross case (K,F), but neither diagonal. -/
def pairCorrelationProbe : Term := Expr.closeFin
  ((.app (.app (.var 1) (.app (.app (.var 0) (.const .bottom)) (.const .top)))
    (.const .bottom) : Expr (Fin 2)).bindFin.bindFin)

/-- λx. x (x BOT TOP) BOT, a callback which does not preserve joins. -/
def boxJoinProbe : Term := Expr.closeFin
  ((.app (.app (.var 0) (.app (.app (.var 0) (.const .bottom)) (.const .top)))
    (.const .bottom) : Expr (Fin 1)).bindFin)

end Hstar.Term

namespace Hstar.Observation.Behavior

theorem boxJoinProbe_apply (x : Behavior) :
    app (Algebra.denote .boxJoinProbe) x = app (app x (app (app x ⊥) ⊤)) ⊥ := by
  simp only [Term.boxJoinProbe, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_bottom, denote_top]
  rfl

/-- BOOX retains alternatives that an arbitrary callback can distinguish. -/
theorem box_join_ne :
    box (Algebra.denote .k) ⊔ box falseSelector ≠ box (Algebra.denote .j) := by
  intro h
  have hb := congrArg (fun e => app e (Algebra.denote .boxJoinProbe)) h
  simp only [sup_app, box_apply, boxJoinProbe_apply, k_apply, falseSelector_apply,
    j_apply, bot_sup_eq, top_sup_eq, sup_idem] at hb
  exact _root_.bot_ne_top hb

theorem boxCast_not_preservesJoin : ¬ PreservesJoin boxCast := by
  intro h
  have he := h (box (Algebra.denote .k)) (box falseSelector)
  rw [boxCast_box_join, boxCast_box, boxCast_box, k_sup_false] at he
  exact box_join_ne he.symm

theorem boolCast_not_preservesJoin : ¬ PreservesJoin boolCast := by
  intro h
  have he := h (Algebra.denote .k) falseSelector
  rw [k_sup_false, boolCast_join, boolCast_k, boolCast_false, k_sup_false] at he
  have hb := congrArg (fun f => app (app f ⊥) ⊥) he
  rw [top_apply, top_apply, j_apply, sup_idem] at hb
  exact _root_.top_ne_bot hb

theorem maybeCast_not_preservesJoin : ¬ PreservesJoin maybeCast := by
  intro h
  have he := h (Algebra.denote .k) (inr ⊥)
  rw [maybeCast_mixed, maybeCast_k, maybeCast_inr] at he
  have hb := congrArg (fun f => app (app f ⊥) ⊥) he
  rw [top_apply, top_apply, sup_app, sup_app, k_apply, inr_apply, bot_apply, sup_idem] at hb
  exact _root_.top_ne_bot hb

theorem sumCast_not_preservesJoin : ¬ PreservesJoin sumCast := by
  intro h
  have he := h (inl ⊥) (inr ⊥)
  rw [sumCast_mixed, sumCast_inl, sumCast_inr] at he
  have hb := congrArg (fun f => app (app f ⊥) ⊥) he
  rw [top_apply, top_apply, sup_app, sup_app, inl_apply, inr_apply, bot_apply, sup_idem] at hb
  exact _root_.top_ne_bot hb

theorem pairCorrelationProbe_apply (a b : Behavior) :
    app (app (Algebra.denote .pairCorrelationProbe) a) b = app (app a (app (app b ⊥) ⊤)) ⊥ := by
  simp only [Term.pairCorrelationProbe, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_bottom, denote_top]
  rfl

theorem prodCast_not_preservesJoin : ¬ PreservesJoin prodCast := by
  intro h
  have he := h (Algebra.pair (Algebra.denote .k) (Algebra.denote .k))
    (Algebra.pair falseSelector falseSelector)
  rw [prodCast_pair_join, prodCast_pair, prodCast_pair, k_sup_false] at he
  have hb := congrArg (fun p => app p (Algebra.denote .pairCorrelationProbe)) he
  simp only [sup_app, pair_apply, pairCorrelationProbe_apply, k_apply, falseSelector_apply,
    j_apply, bot_sup_eq, top_sup_eq] at hb
  exact _root_.top_ne_bot hb

end Hstar.Observation.Behavior
