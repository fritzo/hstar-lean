module

public import Hstar.UniversalAdditivity
import Hstar.Pair.Enumeration

/-!
# An exact common-shape criterion for Church pairs

A Church pair is `⟨r,s⟩ = λf. f r s`. Two such pairs are universally
additive exactly when their join equals the pair of their joined fields.
The forward direction tests universal additivity with pair reconstruction;
the reverse direction observes the collapse equation at an arbitrary
pair callback. This characterizes pairs, without assuming that arbitrary
behaviors have a common pair shape.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

private def pairCallback (g : Behavior) : Behavior :=
  Algebra.comp (app (Algebra.denote .b) g) (Algebra.denote .pair)

private theorem pairCallback_apply (g r s : Behavior) :
    app (app (pairCallback g) r) s = app g (Algebra.pair r s) := by
  rw [pairCallback, comp_apply]
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b) g)
    (Algebra.app (Algebra.denote .pair) r)) s = _
  rw [Algebra.b_apply]
  rfl

private def reconstructPair : Behavior :=
  Algebra.denote (Expr.close (Expr.abstract
    (.app (.app (.const .pair) (.app (.var none) (.const .k)))
      (.app (.var none) (.const (.app .k .identity))))))

private theorem reconstructPair_apply (z : Behavior) :
    app reconstructPair z = Algebra.pair (app z (Algebra.denote .k))
      (app z (app (Algebra.denote .k) (Algebra.denote .identity))) :=
  Algebra.closed_abstract_apply _ z

theorem pair_universallyAdditive_iff (r s r' s' : Behavior) :
    UniversallyAdditive (Algebra.pair r s) (Algebra.pair r' s') ↔
      Algebra.pair r s ⊔ Algebra.pair r' s' = Algebra.pair (r ⊔ r') (s ⊔ s') := by
  constructor
  · intro h
    have hh := h reconstructPair
    simp only [reconstructPair_apply, sup_app, pair_apply, k_apply, identity_apply] at hh
    exact hh.symm
  · intro h g
    have hh := congrArg (fun p => app p (pairCallback g)) h
    rw [sup_app, pair_apply, pair_apply, pair_apply,
      pairCallback_apply, pairCallback_apply, pairCallback_apply] at hh
    rw [h]
    exact hh.symm

/-- Failed common-shape collapse always has one finite convergence test
that requires mixed choices. -/
theorem pair_no_collapse_iff_mixed_test (r s r' s' : Behavior) :
    Algebra.pair r s ⊔ Algebra.pair r' s' ≠ Algebra.pair (r ⊔ r') (s ⊔ s') ↔
      ∃ g : Behavior, app g (Algebra.pair r s ⊔ Algebra.pair r' s') ≠ ⊥ ∧
        app g (Algebra.pair r s) = ⊥ ∧ app g (Algebra.pair r' s') = ⊥ := by
  change ¬ (_ = _) ↔ _
  rw [← pair_universallyAdditive_iff, not_universallyAdditive_iff]

end Hstar.Observation.Behavior
