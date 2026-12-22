module

import Hstar.A.Reduction
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
public import Hstar.A.Eventual
public import Hstar.TypeClosure
import Hstar.FiniteCastSample

/-! # Nonlinear fusion and sharing across finite-range closures -/

@[expose] public section

namespace Hstar.Observation.Behavior

open Filter TypeConstruction

/-- Only the sampled outputs need to lie in a finite set. -/
theorem aBind_eventually_of_finite_image (f : Behavior) (ys : Finset Behavior)
    (h : ∀ b, app (samplePair b) f ∈ ys) :
    ∀ᶠ b in atTop, app (samplePair b) f = app aConstructor f := by
  have he : ∀ᶠ b in atTop, ∀ y ∈ ys, app (samplePair b) f ≤ y ↔ app aConstructor f ≤ y :=
    (eventually_all_finset ys).mpr fun _ _ => samplePair_eventually_comparison _ _
  exact he.mono fun b hb => le_antisymm (app_mono (samplePair_le b) le_rfl)
    ((hb _ (h b)).mp le_rfl)

private theorem attained {k z : Behavior}
    (upper : ∀ r s, Algebra.Admissible r s → app (app k r) s ≤ z)
    (hit : ∀ᶠ b in atTop, app (samplePair b) k = z) : z = app aConstructor k := by
  obtain ⟨b, hb⟩ := hit.exists
  exact le_antisymm (hb.ge.trans (app_mono (samplePair_le b) le_rfl))
    ((aConstructor_head_le_iff k [] z).mpr upper)

theorem aBind_finite_fusion {c : Behavior} (hc : IsClosure c)
    (ys : Finset Behavior) (hr : ∀ x, app c x ∈ ys) (f g k : Behavior)
    (hk : ∀ r s, app (app k r) s = app g (app c (app (app f r) s))) :
    app g (app c (app aConstructor f)) = app aConstructor k := by
  apply attained
  · intro r s h
    rw [hk]
    exact app_mono le_rfl (app_mono le_rfl (aBind_instance_le f [] h))
  refine (hc.eventually_sample ys hr f).mono fun b hb => ?_
  rw [samplePair, widthPair, pair_apply] at hb ⊢
  rw [hk, hb]

theorem aBind_finite_share {c d : Behavior} (hc : IsClosure c) (hd : IsClosure d)
    (ys zs : Finset Behavior) (hr : ∀ x, app c x ∈ ys) (ht : ∀ x, app d x ∈ zs)
    (f g u k : Behavior) (hk : ∀ r s, app (app k r) s =
      app (app u (app c (app (app f r) s))) (app d (app (app g r) s))) :
    app (app u (app c (app aConstructor f))) (app d (app aConstructor g)) =
      app aConstructor k := by
  apply attained
  · intro r s h
    rw [hk]
    exact app_mono (app_mono le_rfl (app_mono le_rfl (aBind_instance_le f [] h)))
      (app_mono le_rfl (aBind_instance_le g [] h))
  refine ((hc.eventually_sample ys hr f).and (hd.eventually_sample zs ht g)).mono ?_
  rintro b ⟨hb, hb'⟩
  rw [samplePair, widthPair, pair_apply] at hb hb' ⊢
  rw [hk, hb, hb']

end Hstar.Observation.Behavior
