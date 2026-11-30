module

public import Hstar.Semi.Join
public import Hstar.Pair.JoinObstruction
import Hstar.AdjointPairs

/-!
# Join preservation by a Church-pair aggregate

A Church pair preserves joins in its callback. An aggregate can therefore
preserve joins while returning arbitrary, possibly nonlinear functions.
This distinction does not require the pair components to preserve joins.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem pair_preservesJoin (r t : Behavior) : PreservesJoin (Algebra.pair r t) := by
  intro f g
  rw [pair_apply, pair_apply, pair_apply, sup_app, sup_app]

/-- This uses the callback supremum law, not join preservation of either component. -/
theorem generatedPairs_preservesJoin : PreservesJoin generatedPairs := by
  intro f g
  apply le_antisymm
  · apply (generatedPairs_apply_le_iff_generated _ _).mpr
    intro p hp
    rw [sup_app, sup_app]
    apply sup_le_sup
    · exact (generatedPairs_apply_le_iff_generated f _).mp le_rfl p hp
    · exact (generatedPairs_apply_le_iff_generated g _).mp le_rfl p hp
  · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

theorem generatedPairs_constant (g : Behavior) :
    app generatedPairs (app (Algebra.denote .k) (app (Algebra.denote .k) g)) = g := by
  apply le_antisymm
  · apply (generatedPairs_apply_le_iff_generated _ g).mpr
    intro p _hp
    rw [k_apply, k_apply]
  · have hp : GeneratedPair ((⊥ : Behavior), ⊤) := safety_generated
    have h := app_mono hp.le_generatedPairs
      (le_rfl : app (Algebra.denote .k) (app (Algebra.denote .k) g) ≤
        app (Algebra.denote .k) (app (Algebra.denote .k) g))
    rw [pair_apply, k_apply, k_apply] at h
    exact h

/-- Returning a nonlinear function does not refute the aggregate's join law. -/
theorem selfApply_not_preservesJoin : ¬ PreservesJoin selfApply := by
  intro h
  have he := h crossProbeLeft crossProbeRight
  have hl : app selfApply crossProbeLeft = ⊥ :=
    (selfApply_apply _).trans crossProbeLeft_self
  have hr : app selfApply crossProbeRight = ⊥ :=
    (selfApply_apply _).trans crossProbeRight_self
  rw [hl, hr, sup_idem] at he
  exact selfApply_join_ne_bot he

theorem generatedPairs_has_nonlinear_output :
    ∃ f : Behavior, ¬ PreservesJoin (app generatedPairs f) := by
  refine ⟨app (Algebra.denote .k) (app (Algebra.denote .k) selfApply), ?_⟩
  rw [generatedPairs_constant]
  exact selfApply_not_preservesJoin

end Hstar.Observation.Behavior
