module

public import Hstar.DefinableClosure

/-!
# Concrete type intersection and comparison on inhabitants

P a d is the corrected V (a ⊔ d). The second operand may be an arbitrary
finite disambiguator; only its prefixed points matter. Comparisons after
an idempotent cast reduce to comparisons on its fixed points, with no
join-preservation hypothesis on the compared functions.
-/

@[expose] public section

namespace Hstar.Term

/-- Pomagma's P, implemented using the corrected finite V. -/
def intersection : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.const .closure)
    (.app (.app (.const .j) (.var (some none))) (.var none)))))

end Hstar.Term

namespace Hstar.Observation.Behavior

def intersection (a d : Behavior) : Behavior := closure (a ⊔ d)

theorem intersection_apply (a d : Behavior) :
    app (app (Algebra.denote .intersection) a) d = intersection a d := by
  change Algebra.app (Algebra.app (Algebra.denote .intersection) a) d = _
  rw [Term.intersection, Algebra.closed_abstract_apply_two]
  change closure (Algebra.app (Algebra.app (Algebra.denote .j) a) d) = _
  rw [Algebra.j_apply]
  rfl

theorem intersection_extensive (a d x : Behavior) : x ≤ app (intersection a d) x :=
  le_closure _ _

theorem intersection_fixed_iff (a d x : Behavior) :
    app (intersection a d) x = x ↔ app a x ≤ x ∧ app d x ≤ x := by
  rw [intersection, closure_eq_iff, sup_app, sup_le_iff]

theorem intersection_idempotent (a d x : Behavior) :
    app (intersection a d) (app (intersection a d) x) = app (intersection a d) x :=
  closure_idempotent _ _

theorem intersection_left (a d x : Behavior) :
    app a (app (intersection a d) x) ≤ app (intersection a d) x :=
  ((intersection_fixed_iff a d _).mp (intersection_idempotent a d x)).1

theorem intersection_right (a d x : Behavior) :
    app d (app (intersection a d) x) ≤ app (intersection a d) x :=
  ((intersection_fixed_iff a d _).mp (intersection_idempotent a d x)).2

theorem intersection_le {a d x y : Behavior} (hxy : x ≤ y)
    (ha : app a y ≤ y) (hd : app d y ≤ y) : app (intersection a d) x ≤ y :=
  closure_le _ hxy (by rw [sup_app]; exact sup_le ha hd)

theorem closure_intersection (a d : Behavior) :
    closure (intersection a d) = intersection a d := by
  apply ext
  intro x
  exact (closure_le _ (intersection_extensive a d x) (intersection_idempotent a d x).le).antisymm
    ((app_mono le_rfl (le_closure (intersection a d) x)).trans (map_closure_le _ _))

/-- A cast's exact fixed-point classification is sufficient for dispatch.
The functions being compared need only be definable, not join preserving. -/
theorem comp_le_iff_of_idempotent (c f g : Behavior)
    (hc : ∀ x, app c (app c x) = app c x) :
    Algebra.comp f c ≤ Algebra.comp g c ↔
      ∀ x, app c x = x → app f x ≤ app g x := by
  constructor
  · intro h x hx
    have he := app_mono h (le_refl x)
    simpa only [comp_apply, hx] using he
  · intro h
    apply Algebra.le_of_app_le
    intro x
    change app (Algebra.comp f c) x ≤ app (Algebra.comp g c) x
    simpa only [comp_apply] using h (app c x) (hc x)

end Hstar.Observation.Behavior
