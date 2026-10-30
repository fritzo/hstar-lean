module

public import Hstar.AritySections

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

private theorem identity_arrow : projectionArrow (Algebra.denote .identity) (Algebra.denote .identity) =
    (Algebra.denote .identity : Behavior) := by
  apply ext
  intro f
  apply ext
  intro x
  rw [projectionArrow_apply, identity_apply, identity_apply, identity_apply]

theorem EtaProjection_squaring_section_bound (p : EtaProjection)
    (h : Algebra.Admissible squaring p.denote) : p.denote ≤ (constantMaskPair 1).2 := by
  induction p with
  | bot => exact _root_.bot_le
  | identity =>
    exfalso
    have hi : (Algebra.denote .identity : Behavior) ≠ ⊥ := by
      intro hz
      have he := congrArg (fun f : Behavior => app f ⊤) hz
      rw [identity_apply, bot_apply] at he
      exact _root_.top_ne_bot he
    apply squaring_arrow_not_admissible (a := Algebra.denote .identity) (b := Algebra.denote .identity)
      le_rfl le_rfl hi hi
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
      · exact False.elim (squaring_arrow_not_admissible (EtaProjection_le_identity a)
          (EtaProjection_le_identity b) haz hbz h)

theorem squaring_section_bound {sec : Behavior} (hs : sec ≤ Algebra.denote .identity)
    (hadm : Algebra.Admissible squaring sec) : sec ≤ (constantMaskPair 1).2 := by
  apply le_of_bohm_bounds
  intro b hb
  obtain ⟨p, hp⟩ := bohm_le_identity_projection b (hb.trans hs)
  rw [hp] at hb ⊢
  exact EtaProjection_squaring_section_bound p (Algebra.admissible_mono hadm le_rfl hb)

theorem admissible_identity_squaring_iff (sec : Behavior) :
    Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ squaring) sec ↔
      sec ≤ (constantMaskPair 1).2 := by
  constructor
  · intro h
    have hs := (Algebra.admissible_sup_left _ _ _).mp h
    exact squaring_section_bound
      (by simpa only [Algebra.Admissible, Algebra.identity_comp] using hs.1) hs.2
  · intro hs
    exact Algebra.admissible_mono (constantMaskPair_generated 1).admissible
      (sup_le (identity_le_constantMaskPair 1) squaring_headArity.le_constantMaskPair) hs

theorem admissible_identity_squaring_le_generated {sec : Behavior}
    (h : Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ squaring) sec) :
    Algebra.pair ((Algebra.denote .identity : Behavior) ⊔ squaring) sec ≤ generatedPairs := by
  have hsec := (admissible_identity_squaring_iff sec).mp h
  exact (pair_mono (sup_le (identity_le_constantMaskPair 1) squaring_headArity.le_constantMaskPair) hsec).trans
    (constantMaskPair_generated 1).le_generatedPairs

end Hstar.Observation.Behavior
