module

public import Hstar.LeastFixedPoint
import Mathlib.Tactic.Widget.Calc

/-!
# A finite SKJ implementation of the corrected closure operator

V a x is the operational least fixed point of y ↦ x ⊔ a y. The fixed-point
leastness theorem is proved in the concrete observations, rather than assumed
from a complete lattice model.
-/

@[expose] public section

namespace Hstar
namespace Term

/-- λa x. Y (B (J x) a), with the verified least-fixed-point implementation. -/
def closure : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.const .leastFixedPoint)
    (.app (.app (.const .b) (.app (.const .j) (.var none))) (.var (some none))))))

/-- DIV = V K, a finite closed SKJ term. -/
def div : Term := .app .closure .k

end Term

namespace Observation.Behavior

def closureBody (a x : Behavior) : Behavior :=
  app (app (Algebra.denote .b) (app (Algebra.denote .j) x)) a

theorem closureBody_apply (a x y : Behavior) :
    app (closureBody a x) y = x ⊔ app a y :=
  (Algebra.b_apply _ _ _).trans (Algebra.j_apply _ _)

def closure (a : Behavior) : Behavior := app (Algebra.denote .closure) a

theorem closure_apply (a x : Behavior) : app (closure a) x = fixed (closureBody a x) := by
  calc
    app (closure a) x = app (Algebra.denote .leastFixedPoint) (closureBody a x) :=
      Algebra.closed_abstract_apply_two _ a x
    _ = fixed (closureBody a x) := leastFixedPoint_apply _

theorem closure_unfold (a x : Behavior) :
    app (closure a) x = x ⊔ app a (app (closure a) x) := by
  calc
    app (closure a) x = fixed (closureBody a x) := closure_apply _ _
    _ = app (closureBody a x) (fixed (closureBody a x)) := fixed_unfold _
    _ = x ⊔ app a (fixed (closureBody a x)) := closureBody_apply _ _ _
    _ = x ⊔ app a (app (closure a) x) :=
      congrArg (fun y => x ⊔ app a y) (closure_apply a x).symm

theorem le_closure (a x : Behavior) : x ≤ app (closure a) x := by
  rw [closure_unfold]
  exact le_sup_left

theorem map_closure_le (a x : Behavior) : app a (app (closure a) x) ≤ app (closure a) x :=
  le_sup_right.trans (closure_unfold a x).symm.le

theorem closure_le (a : Behavior) {x y : Behavior} (hxy : x ≤ y) (hy : app a y ≤ y) :
    app (closure a) x ≤ y := by
  rw [closure_apply]
  apply fixed_le
  rw [closureBody_apply]
  exact sup_le hxy hy

theorem closure_eq_iff (a x : Behavior) : app (closure a) x = x ↔ app a x ≤ x := by
  constructor
  · intro h
    simpa only [h] using map_closure_le a x
  · intro h
    exact (closure_le a le_rfl h).antisymm (le_closure a x)

theorem closure_idempotent (a x : Behavior) :
    app (closure a) (app (closure a) x) = app (closure a) x :=
  (closure_eq_iff a _).mpr (map_closure_le a x)

theorem k_bot : app (Algebra.denote .k) (⊥ : Behavior) = ⊥ := by
  apply sound
  apply equiv_of_head
  intro args
  cases args with
  | nil =>
    constructor
    · intro h
      have hh := (succeeds_app _ _ _).mp h
      cases hh
    · intro h
      exact (not_succeeds_bot _ h).elim
  | cons x xs => simp only [succeeds_app, succeeds_k, not_succeeds_bot]

def div : Behavior := closure (Algebra.denote .k)

theorem denote_div : (Algebra.denote .div : Behavior) = div := rfl

theorem div_bot : app div ⊥ = ⊥ :=
  (closure_le (Algebra.denote .k) le_rfl k_bot.le).antisymm _root_.bot_le

theorem div_top : app div ⊤ = ⊤ := (le_closure (Algebra.denote .k) ⊤).antisymm' _root_.le_top

theorem le_div (x : Behavior) : x ≤ app div x := le_closure _ _

theorem k_div_le (x : Behavior) : app (Algebra.denote .k) (app div x) ≤ app div x :=
  map_closure_le _ _

theorem div_le_apply (x y : Behavior) : app div x ≤ app (app div x) y := by
  calc
    app div x = app (app (Algebra.denote .k) (app div x)) y := (Algebra.k_apply _ _).symm
    _ ≤ app (app div x) y := app_mono (k_div_le x) le_rfl

end Observation.Behavior
end Hstar
