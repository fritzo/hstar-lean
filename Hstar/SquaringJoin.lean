module

public import Hstar.ProjectionArgumentErasure
import Hstar.DeflationCore

/-!
# A balanced nonlinear join: identity and function squaring

The greatest section below I admissible for f ↦ f ∘ f is the one-argument
BOT mask. This covers the entire I/squaring join class by one original
generated pair, not merely the existence of a section.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

def squaring : Behavior :=
  app (app (Algebra.denote .s) (Algebra.denote .b)) (Algebra.denote .identity)

theorem squaring_apply (f : Behavior) : app squaring f = Algebra.comp f f := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .s) (Algebra.denote .b))
    (Algebra.denote .identity)) f = _
  rw [Algebra.s_apply]
  change app (app (Algebra.denote .b) f) (app (Algebra.denote .identity) f) = _
  rw [identity_apply]
  rfl

theorem squaring_headArity : HeadArity squaring 1 1 := by
  intro f xs hxs
  cases xs with
  | nil => cases hxs
  | cons x xs =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hxs)
    subst xs
    refine ⟨[app f x], rfl, ?_⟩
    change app (app squaring f) x = app f (app f x)
    rw [squaring_apply, comp_apply]

/-- A nonzero argument projection would make repeated application demand
two different constant arities at once. -/
theorem squaring_arrow_not_admissible {a b : Behavior}
    (ha : a ≤ Algebra.denote .identity) (hb : b ≤ Algebra.denote .identity)
    (han : a ≠ ⊥) (hbn : b ≠ ⊥) :
    ¬ Algebra.Admissible squaring (projectionArrow a b) := by
  intro hadm
  obtain ⟨na, hna⟩ := constantFix_of_le_identity ha han
  obtain ⟨nb, hnb⟩ := constantFix_of_le_identity hb hbn
  let M := na + nb + 1
  have hM : 0 < M := by omega
  have hfa : ConstantFix a M := hna.at_larger M (by omega)
  have hfa2 : ConstantFix a (M + M) := hna.at_larger (M + M) (by omega)
  have hfb : ConstantFix b M := hnb.at_larger M (by omega)
  let f := power raise M
  let q := app (projectionArrow a b) f
  have hq (x : Behavior) : app q x = (app raise)^[M] (app a x) := by
    change app (app (projectionArrow a b) f) x = _
    rw [projectionArrow_apply]
    change app b (app (power raise M) (app a x)) = _
    rw [power_apply, hfb]
  have hbound := (Algebra.admissible_iff squaring (projectionArrow a b)).mp hadm f
  change app squaring q ≤ f at hbound
  rw [squaring_apply] at hbound
  have heq : M + (M + M) = M + M := by
    apply constant_spine_arity_eq
    intro y
    have hh := app_mono hbound (le_rfl : (app raise)^[M] y ≤ _)
    change app (Algebra.comp q q) ((app raise)^[M] y) ≤ app (power raise M) ((app raise)^[M] y) at hh
    rw [comp_apply, hq, hq, hfa y, power_apply] at hh
    rw [← Function.iterate_add_apply] at hh
    rw [hfa2 y, ← Function.iterate_add_apply] at hh
    exact hh
  omega

theorem squaring_arrowExclusion : ArrowExclusion squaring :=
  fun _ _ ha hb han hbn => squaring_arrow_not_admissible ha hb han hbn

theorem EtaProjection_squaring_section_bound (p : EtaProjection)
    (h : Algebra.Admissible squaring p.denote) : p.denote ≤ (constantMaskPair 1).2 :=
  EtaProjection_section_bound_of_arrow_exclusion squaring squaring_arrowExclusion p h

theorem squaring_section_bound {sec : Behavior} (hs : sec ≤ Algebra.denote .identity)
    (hadm : Algebra.Admissible squaring sec) : sec ≤ (constantMaskPair 1).2 :=
  section_bound_of_arrow_exclusion squaring squaring_arrowExclusion hs hadm

theorem admissible_identity_squaring_iff (sec : Behavior) :
    Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ squaring) sec ↔
      sec ≤ (constantMaskPair 1).2 :=
  admissible_identity_join_iff_of_arrow_exclusion squaring squaring_arrowExclusion squaring_headArity sec

theorem admissible_identity_squaring_le_generated {sec : Behavior}
    (h : Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ squaring) sec) :
    Algebra.pair ((Algebra.denote .identity : Behavior) ⊔ squaring) sec ≤ generatedPairs :=
  admissible_identity_join_le_generated_of_arrow_exclusion squaring squaring_arrowExclusion squaring_headArity h

end Hstar.Observation.Behavior
