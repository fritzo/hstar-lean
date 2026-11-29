module

public import Hstar.Constants
public import Hstar.DefinableClosure
import Mathlib.Order.BoundedOrder.Lattice
import Mathlib.Tactic.Widget.Calc

/-!
# Safe checks for head arity errors

Raise/lower and pull/push are section/retraction pairs. Closing their
conjugation actions gives a finite SKJ closure fixing BOT, I, and TOP and
raising the elementary too-few/too-many argument errors. This is a component
of the SEMI construction; no full fixed-point classification is claimed.
-/

@[expose] public section

namespace Hstar
namespace Term

def lower : Term := Expr.close (Expr.abstract (.app (.var none) (.const .top)))
def push : Term := Expr.close (Expr.abstract (.app (.var none) (.const .bottom)))
def pull : Term := .join .k (.app .k .div)

def raiseAction : Term := Expr.close (Expr.abstract
  (.app (.app (.const .b) (.const .lower))
    (.app (.app (.const .b) (.var none)) (.const .k))))

def pullAction : Term := Expr.close (Expr.abstract
  (.app (.app (.const .b) (.const .push))
    (.app (.app (.const .b) (.var none)) (.const .pull))))

def headCheck : Term := .app .closure (.join .raiseAction .pullAction)

end Term

namespace Observation.Behavior

def raise : Behavior := Algebra.denote .k
def lower : Behavior := Algebra.denote .lower
def push : Behavior := Algebra.denote .push
def pull : Behavior := Algebra.denote .pull
def raiseAction : Behavior := Algebra.denote .raiseAction
def pullAction : Behavior := Algebra.denote .pullAction
def headStep : Behavior := raiseAction ⊔ pullAction
def headCheck : Behavior := closure headStep

theorem lower_apply (x : Behavior) : app lower x = app x ⊤ :=
  (Algebra.closed_abstract_apply _ x).trans (congrArg (app x) denote_top)

theorem push_apply (x : Behavior) : app push x = app x ⊥ :=
  (Algebra.closed_abstract_apply _ x).trans (congrArg (app x) denote_bottom)

theorem pull_apply (x : Behavior) : app pull x = app (Algebra.denote .k) x ⊔ div := by
  calc
    app pull x = app (Algebra.denote .k ⊔ app (Algebra.denote .k) div) x :=
      congrArg (fun f => app f x) (Algebra.j_apply _ _)
    _ = app (Algebra.denote .k) x ⊔ app (app (Algebra.denote .k) div) x := sup_app _ _ _
    _ = app (Algebra.denote .k) x ⊔ div := congrArg (fun y => _ ⊔ y) (k_apply div x)

theorem pull_apply_apply (x y : Behavior) : app (app pull x) y = x ⊔ app div y := by
  rw [pull_apply, sup_app, k_apply]

theorem pull_bot (x : Behavior) : app (app pull x) ⊥ = x := by
  rw [pull_apply, sup_app]
  exact (congrArg₂ (fun a b : Behavior => a ⊔ b) (Algebra.k_apply x ⊥) div_bot).trans (sup_bot_eq x)

theorem pull_top (x : Behavior) : app (app pull x) ⊤ = ⊤ := by
  rw [pull_apply, sup_app]
  exact (congrArg₂ (fun a b : Behavior => a ⊔ b) (Algebra.k_apply x ⊤) div_top).trans (sup_top_eq x)

theorem lower_raise (x : Behavior) : app lower (app raise x) = x := by
  rw [lower_apply]
  exact Algebra.k_apply _ _

theorem push_pull (x : Behavior) : app push (app pull x) = x :=
  (push_apply _).trans (pull_bot x)

theorem lower_pull (x : Behavior) : app lower (app pull x) = ⊤ :=
  (lower_apply _).trans (pull_top x)

theorem lower_raise_pair : Algebra.comp lower raise = Algebra.denote .identity := by
  apply Algebra.ext
  intro x
  exact (Algebra.comp_apply _ _ x).trans ((lower_raise x).trans (Algebra.identity_apply x).symm)

theorem push_pull_pair : Algebra.comp push pull = Algebra.denote .identity := by
  apply Algebra.ext
  intro x
  exact (Algebra.comp_apply _ _ x).trans ((push_pull x).trans (Algebra.identity_apply x).symm)

theorem raiseAction_apply (f : Behavior) :
    app raiseAction f = Algebra.comp lower (Algebra.comp f raise) :=
  Algebra.closed_abstract_apply _ f

theorem pullAction_apply (f : Behavior) :
    app pullAction f = Algebra.comp push (Algebra.comp f pull) :=
  Algebra.closed_abstract_apply _ f

theorem raiseAction_at (f x : Behavior) :
    app (app raiseAction f) x = app (app f (app raise x)) ⊤ := by
  rw [raiseAction_apply, comp_apply, comp_apply, lower_apply]

theorem pullAction_at (f x : Behavior) :
    app (app pullAction f) x = app (app f (app pull x)) ⊥ := by
  rw [pullAction_apply, comp_apply, comp_apply, push_apply]

theorem raiseAction_bot : app raiseAction ⊥ = ⊥ := by
  apply ext
  intro x
  rw [raiseAction_at, bot_apply, bot_apply, bot_apply]

theorem pullAction_bot : app pullAction ⊥ = ⊥ := by
  apply ext
  intro x
  rw [pullAction_at, bot_apply, bot_apply, bot_apply]

theorem raiseAction_identity : app raiseAction (Algebra.denote .identity) = Algebra.denote .identity := by
  apply ext
  intro x
  rw [raiseAction_at, identity_apply, identity_apply]
  exact Algebra.k_apply _ _

theorem pullAction_identity : app pullAction (Algebra.denote .identity) = Algebra.denote .identity := by
  apply ext
  intro x
  rw [pullAction_at, identity_apply, identity_apply, pull_bot]

theorem headStep_bot : app headStep ⊥ = ⊥ := by
  rw [headStep, sup_app, raiseAction_bot, pullAction_bot, sup_idem]

theorem headStep_identity : app headStep (Algebra.denote .identity) = Algebra.denote .identity := by
  rw [headStep, sup_app, raiseAction_identity, pullAction_identity, sup_idem]

theorem headCheck_bot : app headCheck ⊥ = ⊥ :=
  (closure_eq_iff _ _).mpr headStep_bot.le

theorem headCheck_identity : app headCheck (Algebra.denote .identity) = Algebra.denote .identity :=
  (closure_eq_iff _ _).mpr headStep_identity.le

theorem headCheck_top : app headCheck ⊤ = ⊤ :=
  (le_closure headStep ⊤).antisymm' _root_.le_top

theorem le_headCheck (f : Behavior) : f ≤ app headCheck f := le_closure _ _

theorem raise_le_headCheck {f g : Behavior} (h : g ≤ app headCheck f) :
    app raiseAction g ≤ app headCheck f :=
  (app_mono le_sup_left h).trans (map_closure_le headStep f)

theorem pull_le_headCheck {f g : Behavior} (h : g ≤ app headCheck f) :
    app pullAction g ≤ app headCheck f :=
  (app_mono le_sup_right h).trans (map_closure_le headStep f)

theorem pullAction_raise : app pullAction raise = pull := by
  apply ext
  intro x
  rw [pullAction_at]
  exact Algebra.k_apply _ _

theorem raiseAction_pull : app raiseAction pull = ⊤ := by
  apply ext
  intro x
  rw [raiseAction_at, pull_top, top_apply]

theorem raiseAction_push : app raiseAction push = lower := by
  apply ext
  intro x
  rw [raiseAction_at, push_apply, lower_apply]
  exact congrArg (fun f => app f ⊤) (Algebra.k_apply x ⊥)

theorem pullAction_lower : app pullAction lower = ⊤ := by
  apply ext
  intro x
  rw [pullAction_at, lower_apply, pull_top, top_apply, top_apply]

/-- K has one too few arguments for the polymorphic identity type. -/
theorem headCheck_raise : app headCheck raise = ⊤ := by
  have hp : pull ≤ app headCheck raise := pullAction_raise.symm.le.trans (pull_le_headCheck (le_headCheck _))
  have ht : ⊤ ≤ app headCheck raise := raiseAction_pull.symm.le.trans (raise_le_headCheck hp)
  exact ht.antisymm' _root_.le_top

/-- The function λx. x BOT has one too many arguments. -/
theorem headCheck_push : app headCheck push = ⊤ := by
  have hl : lower ≤ app headCheck push := raiseAction_push.symm.le.trans (raise_le_headCheck (le_headCheck _))
  have ht : ⊤ ≤ app headCheck push := pullAction_lower.symm.le.trans (pull_le_headCheck hl)
  exact ht.antisymm' _root_.le_top

theorem denote_headCheck : (Algebra.denote .headCheck : Behavior) = headCheck := by
  change app (Algebra.denote .closure) (app (app (Algebra.denote .j) raiseAction) pullAction) = _
  exact congrArg (app (Algebra.denote .closure)) (j_apply raiseAction pullAction)

end Observation.Behavior
end Hstar
