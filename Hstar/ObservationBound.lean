module

import Hstar.UniversalAdditivity
import Hstar.ClosedLambda
public import Hstar.JoinDegree

/-!
# Counting inputs for arbitrary observations of products

A unary context interpolates between a result obtainable cheaply at BOT
and the full result at TOP. In a pair of such contexts, a failed comparison
needs only one TOP. The other coordinate can use its cheap result.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior ClosedLambda

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

variable {ι : Type} {k l : Nat} {s : Finset ι} {x y : Finset ι → Behavior}

/-- The parameter counts inputs needed at BOT. Each failed comparison
of the full result can spend one more input. -/
structure ObservationBound (k : Nat) (s : Finset ι) (x : Finset ι → Behavior) : Prop where
  context : ∃ d : Behavior, app d TOP = x s ∧
    ∃ t ⊆ s, t.card ≤ k ∧ app d ⊥ ≤ x t
  separate : ∀ g z, ¬ app g (x s) ≤ z →
    ∃ t ⊆ s, t.card ≤ k + 1 ∧ ¬ app g (x t) ≤ z

namespace ObservationBound

theorem exact_of_subset {t : Finset ι} (ht : t ⊆ s) (hc : t.card ≤ k) (he : x s ≤ x t) :
    ObservationBound k s x :=
  ⟨⟨app K (x s), k_apply _ _, t, ht, hc, (k_apply _ _).le.trans he⟩,
    fun _ _ h => ⟨t, ht, hc.trans (Nat.le_succ _), fun e => h ((app_mono le_rfl he).trans e)⟩⟩

theorem error (he : x s = TOP) {t : Finset ι} (ht : t ⊆ s) (hc : t.card ≤ k + 1)
    (hh : x t = TOP) : ObservationBound k s x :=
  ⟨⟨I, (Behavior.identity_apply _).trans he.symm, ∅, Finset.empty_subset _, by simp,
    (Behavior.identity_apply _).le.trans _root_.bot_le⟩,
    fun _ _ h => ⟨t, ht, hc, by rwa [hh, ← he]⟩⟩

theorem map (h : ObservationBound k s x) (f : Behavior) :
    ObservationBound k s (fun t => app f (x t)) := by
  obtain ⟨d, hd, u, hu, cu, eu⟩ := h.context
  refine ⟨⟨Algebra.comp f d, by rw [Behavior.comp_apply, hd], u, hu, cu, ?_⟩, ?_⟩
  · rw [Behavior.comp_apply]
    exact app_mono le_rfl eu
  intro g z hn
  simpa only [Behavior.comp_apply] using h.separate (Algebra.comp g f) z
    (by rwa [Behavior.comp_apply])

theorem transport {r : Finset ι} (h : ObservationBound k r x) (he : x r = y s)
    (hs : ∀ t ⊆ r, ∃ u ⊆ s, u.card ≤ max 1 t.card ∧ x t ≤ y u)
    (hk : 0 < k) : ObservationBound k s y := by
  obtain ⟨d, hd, t, ht, ct, et⟩ := h.context
  obtain ⟨u, hu, cu, eu⟩ := hs t ht
  refine ⟨⟨d, hd.trans he, u, hu, by omega, et.trans eu⟩, ?_⟩
  intro g z hn
  obtain ⟨v, hv, cv, ev⟩ := h.separate g z (by rwa [he])
  obtain ⟨w, hw, cw, ew⟩ := hs v hv
  exact ⟨w, hw, by omega, fun e => ev ((app_mono le_rfl ew).trans e)⟩

private noncomputable def diagonal (a b : Behavior) : Behavior :=
  lam1 (cst (Algebra.denote .pair) ⋆ (cst a ⋆ v0) ⋆ (cst b ⋆ v0))

private theorem diagonal_apply (a b z : Behavior) :
    app (diagonal a b) z = Algebra.pair (app a z) (app b z) := by
  unfold diagonal
  beta

theorem split_top (g a b : Behavior) :
    app g (Algebra.pair (app a TOP) (app b TOP)) =
      app g (Algebra.pair (app a TOP) (app b ⊥)) ⊔
      app g (Algebra.pair (app a ⊥) (app b TOP)) := by
  let f := lam2 (cst g ⋆ (cst (Algebra.denote .pair) ⋆ (cst a ⋆ v1) ⋆ (cst b ⋆ v0)))
  have hf (u v : Behavior) : app (evalAt f) (Algebra.pair u v) =
      app g (Algebra.pair (app a u) (app b v)) := by
    rw [evalAt_apply, show app (Algebra.pair u v) f = app (app f u) v from Algebra.pair_apply _ _ _]
    unfold f
    beta
  have he := topBotPair_universallyAdditive (evalAt f)
  rwa [topBotPair_sup_botTopPair, topBotPair, botTopPair, hf, hf, hf] at he

theorem pair (ha : ObservationBound k s x) (hb : ObservationBound l s y)
    (hx : Monotone x) (hy : Monotone y) :
    ObservationBound (k + l) s (fun t => Algebra.pair (x t) (y t)) := by
  classical
  obtain ⟨a, ea, u, hu, cu, eu⟩ := ha.context
  obtain ⟨b, eb, v, hv, cv, ev⟩ := hb.context
  refine ⟨⟨diagonal a b, by rw [diagonal_apply, ea, eb], u ∪ v, Finset.union_subset hu hv,
    (Finset.card_union_le _ _).trans (Nat.add_le_add cu cv), ?_⟩, ?_⟩
  · rw [diagonal_apply]
    exact app_mono (app_mono le_rfl (eu.trans (hx Finset.subset_union_left)))
      (ev.trans (hy Finset.subset_union_right))
  intro g z hn
  change ¬ app g (Algebra.pair (x s) (y s)) ≤ z at hn
  rw [← ea, ← eb, split_top, sup_le_iff, ea, eb] at hn
  by_cases h : app g (Algebra.pair (x s) (app b ⊥)) ≤ z
  · let f := Algebra.comp g (app (Algebra.denote .pair) (app a ⊥))
    have hf (w) : app f w = app g (Algebra.pair (app a ⊥) w) := Behavior.comp_apply _ _ _
    obtain ⟨t, ht, ct, et⟩ := hb.separate f z (by rw [hf]; exact fun e => hn ⟨h, e⟩)
    rw [hf] at et
    refine ⟨u ∪ t, Finset.union_subset hu ht, (Finset.card_union_le _ _).trans (by omega),
      fun e => et ((app_mono le_rfl ?_).trans e)⟩
    exact app_mono (app_mono le_rfl (eu.trans (hx Finset.subset_union_left)))
      (hy Finset.subset_union_right)
  · let f := lam1 (cst g ⋆ (cst (Algebra.denote .pair) ⋆ v0 ⋆ cst (app b ⊥)))
    have hf (w) : app f w = app g (Algebra.pair w (app b ⊥)) := by
      unfold f
      beta
    obtain ⟨t, ht, ct, et⟩ := ha.separate f z (by rwa [hf])
    rw [hf] at et
    refine ⟨t ∪ v, Finset.union_subset ht hv, (Finset.card_union_le _ _).trans (by omega),
      fun e => et ((app_mono le_rfl ?_).trans e)⟩
    exact app_mono (app_mono le_rfl (hx Finset.subset_union_left))
      (ev.trans (hy Finset.subset_union_right))

end ObservationBound

def ContextDegree (k : Nat) (a : Behavior) : Prop :=
  ∀ ⦃ι : Type⦄ (s : Finset ι) (v : ι → Behavior),
    ObservationBound k s (fun t => app a (t.sup v))

theorem ContextDegree.degree {a : Behavior} (h : ContextDegree k a) (g : Behavior) :
    JoinDegree (k + 1) (Algebra.comp g a) := by
  intro s z hn
  simpa only [Behavior.comp_apply] using (h s id).separate g z (by rwa [Behavior.comp_apply] at hn)

end Hstar.TypeConstruction
