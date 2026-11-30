module

public import Hstar.AritySections
public import Hstar.Eta.Projections
import Hstar.AdjointPairs
import Hstar.Pair.Approximation

/-! A uniform argument-erasure criterion for sections below identity. -/

@[expose] public section

namespace Hstar.Observation.Behavior

def ArrowExclusion (r : Behavior) : Prop :=
  ∀ a b : Behavior, a ≤ Algebra.denote .identity → b ≤ Algebra.denote .identity →
    a ≠ ⊥ → b ≠ ⊥ → ¬ Algebra.Admissible r (projectionArrow a b)

private theorem identity_arrow : projectionArrow (Algebra.denote .identity) (Algebra.denote .identity) =
    (Algebra.denote .identity : Behavior) := by
  apply ext
  intro f
  apply ext
  intro x
  rw [projectionArrow_apply, identity_apply, identity_apply, identity_apply]

theorem EtaProjection_section_bound_of_arrow_exclusion (r : Behavior) (hex : ArrowExclusion r)
    (p : EtaProjection) (h : Algebra.Admissible r p.denote) : p.denote ≤ (constantMaskPair 1).2 := by
  induction p with
  | bot => exact _root_.bot_le
  | identity =>
    exfalso
    have hi : (Algebra.denote .identity : Behavior) ≠ ⊥ := by
      intro hz
      have he := congrArg (fun f : Behavior => app f ⊤) hz
      rw [identity_apply, bot_apply] at he
      exact _root_.top_ne_bot he
    apply hex (Algebra.denote .identity) (Algebra.denote .identity) le_rfl le_rfl hi hi
    rwa [identity_arrow]
  | join a b ha hb =>
    exact sup_le (ha (Algebra.admissible_mono h le_rfl le_sup_left))
      (hb (Algebra.admissible_mono h le_rfl le_sup_right))
  | arrow a b _ _ =>
    by_cases haz : a.denote = ⊥
    · apply Algebra.le_of_app_le
      intro f
      apply Algebra.le_of_app_le
      intro x
      change app (app (projectionArrow a.denote b.denote) f) x ≤ app (app (constantMaskPair 1).2 f) x
      rw [projectionArrow_apply, haz, bot_apply, constantMaskPair_section_succ,
        show (constantMaskPair 0).2 = Algebra.denote .identity from rfl, identity_apply]
      simpa only [identity_apply] using app_mono (EtaProjection_le_identity b) (le_rfl : app f ⊥ ≤ _)
    · by_cases hbz : b.denote = ⊥
      · have hz : (EtaProjection.arrow a b).denote = (⊥ : Behavior) := by
          apply ext
          intro f
          apply ext
          intro x
          change app (app (projectionArrow a.denote b.denote) f) x = app (app (⊥ : Behavior) f) x
          rw [projectionArrow_apply, hbz, bot_apply, bot_apply, bot_apply]
        rw [hz]
        exact _root_.bot_le
      · exact False.elim (hex a.denote b.denote (EtaProjection_le_identity a)
          (EtaProjection_le_identity b) haz hbz h)

theorem section_bound_of_arrow_exclusion (r : Behavior) (hex : ArrowExclusion r)
    {sec : Behavior} (hs : sec ≤ Algebra.denote .identity) (hadm : Algebra.Admissible r sec) :
    sec ≤ (constantMaskPair 1).2 := by
  apply le_of_bohm_bounds
  intro b hb
  obtain ⟨p, hp⟩ := bohm_le_identity_projection b (hb.trans hs)
  rw [hp] at hb ⊢
  exact EtaProjection_section_bound_of_arrow_exclusion r hex p (Algebra.admissible_mono hadm le_rfl hb)

theorem admissible_identity_join_iff_of_arrow_exclusion (r : Behavior)
    (hex : ArrowExclusion r) (hr : HeadArity r 1 1) (sec : Behavior) :
    Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ r) sec ↔ sec ≤ (constantMaskPair 1).2 := by
  constructor
  · intro h
    have hs := (Algebra.admissible_sup_left _ _ _).mp h
    exact section_bound_of_arrow_exclusion r hex
      (by simpa only [Algebra.Admissible, Algebra.identity_comp] using hs.1) hs.2
  · intro hs
    exact Algebra.admissible_mono (constantMaskPair_generated 1).admissible
      (sup_le (identity_le_constantMaskPair 1) hr.le_constantMaskPair) hs

theorem admissible_identity_join_le_generated_of_arrow_exclusion (r : Behavior)
    (hex : ArrowExclusion r) (hr : HeadArity r 1 1) {sec : Behavior}
    (h : Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ r) sec) :
    Algebra.pair ((Algebra.denote .identity : Behavior) ⊔ r) sec ≤ generatedPairs := by
  have hsec := (admissible_identity_join_iff_of_arrow_exclusion r hex hr sec).mp h
  exact (pair_mono (sup_le (identity_le_constantMaskPair 1) hr.le_constantMaskPair) hsec).trans
    (constantMaskPair_generated 1).le_generatedPairs

end Hstar.Observation.Behavior
