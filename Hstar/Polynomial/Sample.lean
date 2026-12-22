module

import Hstar.A.Reduction
import Mathlib.Order.Filter.AtTopBot.Basic
public import Hstar.A.Eventual
public import Hstar.JoinDegreeCalculus
public import Hstar.Polynomial.Types
import Hstar.FiniteCastSample
import Hstar.Polynomial.FiniteWitness

/-! # When a single A instance suffices after a raw polynomial cast -/

@[expose] public section

namespace Hstar.Polynomial

open Observation (Behavior)
open Observation.Behavior JoinDegree TypeConstruction Filter ClosedLambda

variable {m : Nat}

theorem nullary_eventually_sample (m : Nat) (g : Behavior) :
    ∀ᶠ b in atTop, app (raw (fun _ : Fin m => 0)) (app (samplePair b) g) =
      app (raw (fun _ : Fin m => 0)) (app aConstructor g) := by
  classical
  have hc : IsClosure (raw (fun _ : Fin m => 0)) := raw_closure _
  apply hc.eventually_sample (insert Top.top (Finset.univ.image (nullaryJoin (m := m)))) _ g
  intro x
  rcases (raw_nullary_fixed_iff _).mp (hc.idempotent x) with h | ⟨tags, h⟩
  · exact Finset.mem_insert.mpr (.inl h)
  · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨tags, Finset.mem_univ _, h.symm⟩))

/-- Duplicating the readback after the cast permits independent choices.
Duplicating any one instance still has to respect its shared pair. -/
theorem payload_comparison_fails {a : Fin m → Nat} (j : Fin m) (hj : 0 < a j) :
    ∃ f g z, (∀ p : Instance, app g (app (raw a) (callback f p)) ≤ z) ∧
      ¬ app g (app (raw a) (app aConstructor f)) ≤ z := by
  obtain ⟨f, args, hl, hr⟩ := payload_readback j hj
  let g := lam1 (cst (Algebra.denote .pair) ⋆ (cst (stackMap args) ⋆ v0) ⋆
    (cst (stackMap args) ⋆ v0))
  have hg (x) : app g x = Algebra.pair (applyList x args) (applyList x args) := by
    rw [← stackMap_apply]
    unfold g
    beta
  refine ⟨f, g, app aConstructor (Algebra.denote .duplicateBoundPair), ?_, ?_⟩
  · intro p
    have he := hr {p}
    rw [Finset.sup_singleton, Finset.sup_singleton] at he
    rw [hg, he, pairValue, ← duplicateBoundPair_apply]
    exact aBind_instance_le _ [] p.property
  · rw [hg]
    exact fun h => aBind_duplicate_strict.not_ge ((app_mono (app_mono le_rfl hl) hl).trans h)

theorem instance_comparison_iff (a : Fin m → Nat) :
    (∀ f g z, (∀ p : Instance, app g (app (raw a) (callback f p)) ≤ z) →
      app g (app (raw a) (app aConstructor f)) ≤ z) ↔ ∀ j, a j = 0 := by
  constructor
  · intro h j
    by_contra hn
    obtain ⟨f, g, z, he, hne⟩ := payload_comparison_fails j (Nat.pos_of_ne_zero hn)
    exact hne (h f g z he)
  intro ha f g z h
  rw [funext ha] at h ⊢
  obtain ⟨b, hb⟩ := (nullary_eventually_sample m f).exists
  rw [← hb, samplePair, widthPair, Behavior.pair_apply]
  exact h ⟨(_, _), widthPair_admissible (sampleWidth b)⟩

/-- For exact results the finite-selection threshold and the single-pair
threshold coincide, including the empty signature. -/
theorem eventually_sample_iff (a : Fin m → Nat) :
    (∀ f, ∀ᶠ b in atTop, app (raw a) (app (samplePair b) f) =
      app (raw a) (app aConstructor f)) ↔ ∀ j, a j = 0 := by
  constructor
  · intro h
    apply (finite_witness_iff a).mp
    intro f
    obtain ⟨b, hb⟩ := (h f).exists
    rw [samplePair, widthPair, Behavior.pair_apply] at hb
    refine ⟨{⟨(_, _), widthPair_admissible (sampleWidth b)⟩}, ?_⟩
    rw [Finset.sup_singleton]
    exact hb.symm
  intro ha
  rw [funext ha]
  exact nullary_eventually_sample m

end Hstar.Polynomial
