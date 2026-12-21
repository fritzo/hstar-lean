module

public import Hstar.SeparatedFamily
import Hstar.SelectionData

/-!
# Transporting selection obstructions through order embeddings

It suffices to preserve closed targets. The inputs to be selected may
be arbitrary behaviors.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

def CastEmbedding (a b : Behavior) : Prop :=
  ∃ f : Behavior → Behavior, (∀ x y, f x ≤ f y ↔ x ≤ y) ∧
    ∀ y, app a y = y → app b (f y) = f y

variable {a b : Behavior} {k l : Nat}

namespace CastEmbedding

theorem pull (e : CastEmbedding a b) (s : SelectionBound k b) : SelectionBound k a := by
  obtain ⟨f, hf, hc⟩ := e
  intro ι v
  obtain ⟨t, ht, he⟩ := s (f ∘ v)
  exact ⟨t, ht, fun y hy h i => (hf _ _).mp
    (he _ (hc y hy) (fun j hj => (hf _ _).mpr (h j hj)) i)⟩

theorem lift (e : CastEmbedding a b) (s : SeparatedFamily k a) : SeparatedFamily k b := by
  obtain ⟨f, hf, hc⟩ := e
  exact s.lift f hf hc

theorem prod_left (ha : IsClosure a) (hb : IsClosure b) : CastEmbedding a (prodType a b) := by
  refine ⟨fun x => Algebra.pair x TOP, fun x y => ?_, fun y hy => ?_⟩
  · simp [SeparatedFamily.pair_order]
  · exact (prodType_fixed_iff ha hb).mpr
      (.inr ⟨_, _, rfl, hy, le_antisymm _root_.le_top (hb.extensive _)⟩)

theorem prod_right (ha : IsClosure a) (hb : IsClosure b) : CastEmbedding b (prodType a b) := by
  refine ⟨fun x => Algebra.pair TOP x, fun x y => ?_, fun y hy => ?_⟩
  · simp [SeparatedFamily.pair_order]
  · exact (prodType_fixed_iff ha hb).mpr
      (.inr ⟨_, _, rfl, le_antisymm _root_.le_top (ha.extensive _), hy⟩)

theorem sum_left (ha : IsClosure a) (hb : IsClosure b) : CastEmbedding a (sumType a b) := by
  refine ⟨inl, fun x y => ⟨?_, fun e => app_mono le_rfl e⟩, fun y hy =>
    (sumType_fixed_iff ha hb).mpr (.inr (.inr (.inl ⟨y, rfl, hy⟩)))⟩
  intro e
  simpa only [inl_apply, Behavior.identity_apply] using
    app_mono (app_mono e (le_refl I)) (le_refl I)

theorem sum_right (ha : IsClosure a) (hb : IsClosure b) : CastEmbedding b (sumType a b) :=
  ⟨inr, fun x y => ⟨SelectionBound.inr_reflect x y, fun e => app_mono le_rfl e⟩, fun y hy =>
    (sumType_fixed_iff ha hb).mpr (.inr (.inr (.inr ⟨y, rfl, hy⟩)))⟩

theorem maybe (ha : IsClosure a) : CastEmbedding a (maybeType a) :=
  ⟨inr, fun x y => ⟨SelectionBound.inr_reflect x y, fun e => app_mono le_rfl e⟩, fun y hy =>
    (maybeType_fixed_iff ha).mpr (.inr (.inr (.inr ⟨y, rfl, hy⟩)))⟩

theorem arrow (a b : Behavior) : CastEmbedding b (TypeConstruction.arrow a b) := by
  refine ⟨app K, fun x y => ⟨?_, fun e => app_mono le_rfl e⟩, ?_⟩
  · intro h
    simpa only [k_apply] using app_mono h (le_refl I)
  · intro y hy
    apply Behavior.ext
    intro x
    rw [arrow_apply, k_apply, k_apply, hy]

end CastEmbedding

theorem SeparatedFamily.sum (sa : SeparatedFamily k a) (sb : SeparatedFamily l b)
    (ha : IsClosure a) (hb : IsClosure b) : SeparatedFamily (max k l) (sumType a b) := by
  rcases le_total k l with e | e
  · rw [max_eq_right e]
    exact (CastEmbedding.sum_right ha hb).lift sb
  · rw [max_eq_left e]
    exact (CastEmbedding.sum_left ha hb).lift sa

end Hstar.TypeConstruction
