module

public import Hstar.A.Eventual
public import Hstar.FiniteShape
import Hstar.Polynomial.FiniteWitness
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Hstar.ProductDegree

/-! # One exact pair suffices for finite-range casts after A -/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior Filter

/-- The candidate upper bounds only have to cover the smaller closed
values. They need not enumerate the whole range of the cast. -/
theorem IsClosure.eventually_sample_of_bounds {a : Behavior} (ha : IsClosure a)
    (f : Behavior) (ys : Finset Behavior)
    (cover : ∀ y, app a y = y → y < app a (app Behavior.aConstructor f) →
      ∃ z ∈ ys, y ≤ z ∧ ¬ app Behavior.aConstructor f ≤ z) :
    ∀ᶠ b in atTop, app a (app (samplePair b) f) = app a (app Behavior.aConstructor f) := by
  have h : ∀ᶠ b in atTop, ∀ z ∈ ys, app (samplePair b) f ≤ z ↔ app Behavior.aConstructor f ≤ z :=
    (eventually_all_finset ys).mpr fun z _ => samplePair_eventually_comparison f z
  refine h.mono fun b hb => ?_
  have he := app_mono (le_refl a) (app_mono (samplePair_le b) (le_refl f))
  by_contra hn
  obtain ⟨z, hz, hle, he'⟩ := cover _ (ha.idempotent _) (lt_of_le_of_ne he hn)
  exact he' ((hb z hz).mp ((ha.extensive _).trans hle))

theorem IsClosure.eventually_sample {a : Behavior} (ha : IsClosure a)
    (ys : Finset Behavior) (hr : ∀ x, app a x ∈ ys) (f : Behavior) :
    ∀ᶠ b in atTop, app a (app (samplePair b) f) = app a (app Behavior.aConstructor f) := by
  apply ha.eventually_sample_of_bounds f ys
  intro y hy h
  exact ⟨y, hy ▸ hr y, le_rfl, fun e => h.not_ge (close_le_of_fixed hy e)⟩

namespace FiniteShape

theorem eventually_sample (s : FiniteShape) (f : Behavior) :
    ∀ᶠ b in atTop, app s.cast (app (samplePair b) f) = app s.cast (app Behavior.aConstructor f) := by
  obtain ⟨ys, _, hr⟩ := s.sound.range
  exact s.sound.closed.eventually_sample ys hr f

/-- The same exact pair suffices for every query in a prescribed finite batch. -/
theorem shared_exact (qs : Finset (FiniteShape × Behavior)) :
    ∃ r t : Behavior, Algebra.comp r t = Algebra.denote Term.identity ∧
      ∀ q ∈ qs, app q.1.cast (app (app q.2 r) t) = app q.1.cast (app Behavior.aConstructor q.2) := by
  have h : ∀ᶠ b in atTop, ∀ q ∈ qs,
      app q.1.cast (app (samplePair b) q.2) = app q.1.cast (app Behavior.aConstructor q.2) :=
    (eventually_all_finset qs).mpr fun q _ => q.1.eventually_sample q.2
  obtain ⟨b, hb⟩ := h.exists
  refine ⟨_, _, widthPair_exact (sampleWidth b), fun q hq => ?_⟩
  have he := hb q hq
  rwa [samplePair, widthPair, Behavior.pair_apply] at he

/-- Consumers may duplicate their argument. No degree premise is needed. -/
theorem sample_comparison (s : FiniteShape) (f g z : Behavior) :
    app g (app s.cast (app Behavior.aConstructor f)) ≤ z ↔
      ∀ b, app g (app s.cast (app (samplePair b) f)) ≤ z := by
  constructor
  · intro h b
    exact (app_mono le_rfl (app_mono le_rfl (app_mono (samplePair_le b) le_rfl))).trans h
  intro h
  obtain ⟨b, hb⟩ := (s.eventually_sample f).exists
  rw [← hb]
  exact h b

theorem instance_comparison (s : FiniteShape) (f g z : Behavior) :
    app g (app s.cast (app Behavior.aConstructor f)) ≤ z ↔
      ∀ r t, Algebra.Admissible r t → app g (app s.cast (app (app f r) t)) ≤ z := by
  constructor
  · intro h r t ht
    have he := app_mono (pair_le_aConstructor ht) (le_refl f)
    rw [Behavior.pair_apply] at he
    exact (app_mono le_rfl (app_mono le_rfl he)).trans h
  intro h
  rw [sample_comparison]
  intro b
  rw [samplePair, widthPair, Behavior.pair_apply]
  exact h _ _ (widthPair_admissible _)

end FiniteShape

/-- Reversing the quantifiers fails for every nonconstant observer.
The callback defeats every subfamily of the proposed finite pool. -/
theorem no_fixed_pool {g : Behavior} (hg : ∃ x y, app g x ≠ app g y)
    (pool : Finset JoinDegree.Instance) :
    ∃ f, ∀ t ⊆ pool, app g (t.sup (JoinDegree.callback f)) < app g (app aConstructor f) := by
  obtain ⟨n, ht, hb⟩ := aConstructor_no_finite pool
  have hbot (p) (hp : p ∈ pool) : JoinDegree.callback (widthProbe n) p ≤ ⊥ := by
    have h := app_mono (Finset.le_sup (f := pairValue) hp) (le_refl (widthProbe n))
    rw [pairValue, Behavior.pair_apply, hb] at h
    exact h
  refine ⟨widthProbe n, fun t h => ?_⟩
  rw [ht, le_bot_iff.mp (Finset.sup_le fun p hp => hbot p (h hp))]
  refine lt_of_le_not_ge (app_mono le_rfl _root_.bot_le) ?_
  intro e
  obtain ⟨x, y, hne⟩ := hg
  have hl (u v : Behavior) : app g u ≤ app g v :=
    (app_mono le_rfl _root_.le_top).trans (e.trans (app_mono le_rfl _root_.bot_le))
  exact hne (le_antisymm (hl x y) (hl y x))

end Hstar.TypeConstruction
