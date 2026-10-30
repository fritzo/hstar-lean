module

public import Hstar.EtaProjections
public import Hstar.ConjugationCompleteness
public import Hstar.CallbackReconstruction

/-!
# Join preservation below identity

Every finite eta projection preserves joins. Observational continuity
extends this to arbitrary definable maps below I. In particular an
admissible composite is additive, even when its individual components
are nonlinear.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem EtaProjection_preservesJoin (p : EtaProjection) : PreservesJoin p.denote := by
  induction p with
  | bot => exact bot_preservesJoin
  | identity => exact identity_preservesJoin
  | join a b ha hb =>
    intro x y
    change app (a.denote ⊔ b.denote) (x ⊔ y) =
      app (a.denote ⊔ b.denote) x ⊔ app (a.denote ⊔ b.denote) y
    rw [sup_app, ha, hb, sup_app, sup_app]
    exact sup_sup_sup_comm _ _ _ _
  | arrow a b _ hb =>
    exact comp_preservesJoin (post_preservesJoin hb) (pre_preservesJoin a.denote)

theorem app_le_of_bohm (f x z : Behavior)
    (h : ∀ b : Bohm 0, b.denote Fin.elim0 ≤ f → app (b.denote Fin.elim0) x ≤ z) : app f x ≤ z := by
  induction x using Quotient.inductionOn with | h code
  exact (Context.appLeft .hole code).act_le_of_bohm h

theorem preservesJoin_of_le_identity (f : Behavior) (hf : f ≤ Algebra.denote .identity) : PreservesJoin f := by
  intro x y
  apply le_antisymm
  · apply app_le_of_bohm f (x ⊔ y) (app f x ⊔ app f y)
    intro b hb
    obtain ⟨p, hp⟩ := bohm_le_identity_projection b (hb.trans hf)
    rw [hp, EtaProjection_preservesJoin]
    exact sup_le_sup (app_mono (hp ▸ hb) le_rfl) (app_mono (hp ▸ hb) le_rfl)
  · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

/-- Linearity on joined section outputs follows from admissibility alone. -/
theorem admissible_join_section {r s : Behavior} (h : Algebra.Admissible r s) (x y : Behavior) :
    app r (app s x ⊔ app s y) = app r (app s x) ⊔ app r (app s y) := by
  apply le_antisymm
  · have hs : app s x ⊔ app s y ≤ app s (x ⊔ y) :=
      sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)
    have he := preservesJoin_of_le_identity (Algebra.comp r s) h x y
    simp only [comp_apply] at he
    exact (app_mono le_rfl hs).trans_eq he
  · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

end Hstar.Observation.Behavior
