module

public import Hstar.Semi.Separation
public import Mathlib.Order.GaloisConnection.Defs
import Hstar.AdjointPairs
import Hstar.Semi.Repair

/-!
# The opposite arity adjunction and a reconstruction boundary

K is left adjoint to push, as well as right adjoint to lower. Its counit
K ∘ push is a proper nonbottom deflation below I. It remains fixed by the
post-lifted conjugation supremum, whereas unrestricted conjugation sends
it to I. Thus reconstruction cannot drop the shape constraint on lifted
pair witnesses. Coverage of the pair (K,push) itself is not asserted here.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar.Observation.Behavior

open scoped Algebra

theorem raise_push_galois : GaloisConnection (app raise) (app push) := by
  intro x y
  constructor
  · intro h
    have hb := app_mono h (le_refl (⊥ : Behavior))
    change app (app (Algebra.denote .k) x) ⊥ ≤ app y ⊥ at hb
    rwa [k_apply, ← push_apply] at hb
  · intro h
    apply Algebra.le_of_app_le
    intro z
    change app (app (Algebra.denote .k) x) z ≤ app y z
    rw [k_apply]
    exact h.trans (by rw [push_apply]; exact app_mono le_rfl _root_.bot_le)

theorem raise_push_admissible : Algebra.Admissible raise push :=
  galois_admissible raise_push_galois

def arityDeflation : Behavior := Algebra.comp raise push

theorem arityDeflation_apply (f x : Behavior) :
    app (app arityDeflation f) x = app f ⊥ := by
  rw [arityDeflation, comp_apply]
  change app (app (Algebra.denote .k) (app push f)) x = _
  rw [k_apply, push_apply]

theorem arityDeflation_eq_pre_bot : arityDeflation = app (Algebra.denote .cb) ⊥ := by
  apply ext
  intro f
  apply ext
  intro x
  rw [arityDeflation_apply]
  change app f ⊥ = Algebra.denote .cb ⬝ (⊥ : Behavior) ⬝ f ⬝ x
  rw [Algebra.cb_apply]
  change app f ⊥ = app f (app (⊥ : Behavior) x)
  rw [bot_apply]

theorem arityDeflation_le_identity : arityDeflation ≤ Algebra.denote .identity :=
  raise_push_admissible

theorem arityDeflation_ne_bot : arityDeflation ≠ ⊥ := by
  intro he
  have hb := congrArg (fun u : Behavior => app (app u ⊤) ⊥) he
  rw [arityDeflation_apply, top_apply, bot_apply, bot_apply] at hb
  exact bot_ne_top hb.symm

theorem arityDeflation_ne_identity : arityDeflation ≠ Algebra.denote .identity := by
  intro he
  have hb := congrArg (fun u : Behavior => app u (Algebra.denote .identity)) he
  have hh : app arityDeflation (Algebra.denote .identity) = ⊥ := by
    apply ext
    intro x
    rw [arityDeflation_apply, identity_apply, bot_apply]
  rw [hh, identity_apply] at hb
  have ht := app_mono hb.symm.le (le_refl (⊤ : Behavior))
  rw [identity_apply, bot_apply] at ht
  exact not_le_of_gt bot_lt_top ht

/-- Covariant output coercions leave arbitrary input precomposition bounded. -/
theorem admissible_post_preconjugation_le {r s : Behavior}
    (h : Algebra.Admissible r s) (a : Behavior) :
    pairConjugate (postPair (r, s)) (app (Algebra.denote .cb) a) ≤
      app (Algebra.denote .cb) a := by
  apply Algebra.le_of_app_le
  intro f
  apply Algebra.le_of_app_le
  intro x
  rw [pairConjugate, Algebra.comp_apply, Algebra.comp_apply]
  change Algebra.denote .b ⬝ r ⬝
    (Algebra.denote .cb ⬝ a ⬝ (Algebra.denote .b ⬝ s ⬝ f)) ⬝ x ≤
      Algebra.denote .cb ⬝ a ⬝ f ⬝ x
  simp only [Algebra.b_apply, Algebra.cb_apply]
  exact (Algebra.admissible_iff r s).mp h (app f (app a x))

/-- Contravariant input coercions leave arbitrary output postcomposition bounded. -/
theorem admissible_pre_postconjugation_le {r s : Behavior}
    (h : Algebra.Admissible r s) (b : Behavior) :
    pairConjugate (prePair (r, s)) (app (Algebra.denote .b) b) ≤
      app (Algebra.denote .b) b := by
  apply Algebra.le_of_app_le
  intro f
  apply Algebra.le_of_app_le
  intro x
  rw [pairConjugate, Algebra.comp_apply, Algebra.comp_apply]
  change Algebra.denote .cb ⬝ s ⬝
    (Algebra.denote .b ⬝ b ⬝ (Algebra.denote .cb ⬝ r ⬝ f)) ⬝ x ≤
      Algebra.denote .b ⬝ b ⬝ f ⬝ x
  simp only [Algebra.b_apply, Algebra.cb_apply]
  exact app_mono le_rfl (app_mono le_rfl ((Algebra.admissible_iff r s).mp h x))

theorem post_conjugate_arityDeflation_le {r s : Behavior} (h : Algebra.Admissible r s) :
    pairConjugate (postPair (r, s)) arityDeflation ≤ arityDeflation := by
  rw [arityDeflation_eq_pre_bot]
  exact admissible_post_preconjugation_le h ⊥

theorem semiCandidate_arityDeflation :
    app semiCandidate arityDeflation = Algebra.denote .identity :=
  semiCandidate_eq_identity_of_le arityDeflation_ne_bot arityDeflation_le_identity

/-- The unrestricted conjugation supremum strictly exceeds a common bound
of the post-restricted family, so it does not compute that family's supremum. -/
theorem semiCandidate_arityDeflation_not_le :
    ¬ app semiCandidate arityDeflation ≤ arityDeflation := by
  rw [semiCandidate_arityDeflation]
  intro h
  exact arityDeflation_ne_identity (arityDeflation_le_identity.antisymm h)

end Hstar.Observation.Behavior
