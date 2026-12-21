module

import Mathlib.Data.Fintype.BigOperators
public import Hstar.SelectionBound
public import Hstar.TestableAlgebraic
import Hstar.SelectionData

/-!
# Computing finite range and selection bounds together

Track range size because an arrow observes its input at each argument in
the domain range. The resulting function itself can serve as an argument
of another arrow.
-/

@[expose] public noncomputable section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

structure CastBound (a : Behavior) (n k : Nat) : Prop where
  closed : IsClosure a
  range : ∃ xs : Finset Behavior, xs.card ≤ n ∧ ∀ x, app a x ∈ xs
  selection : SelectionBound k a

namespace CastBound

variable {a b : Behavior} {m n k l : Nat}

theorem bool : CastBound boolCast 4 2 := by
  classical
  refine ⟨closure_boolCast, ⟨{⊥, K, falseSelector, TOP}, ?_, ?_⟩, SelectionBound.bool⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  · intro x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (boolCast_fixed_iff _).mp (IsClosure.idempotent closure_boolCast x)

theorem prod (ha : CastBound a m k) (hb : CastBound b n l) :
    CastBound (prodType a b) (m * n + 1) (max 1 (k + l)) := by
  classical
  obtain ⟨xs, hx, hx'⟩ := ha.range
  obtain ⟨ys, hy, hy'⟩ := hb.range
  have hc : IsClosure (prodType a b) := closure_intersection _ _
  refine ⟨hc, ⟨insert TOP ((xs ×ˢ ys).image fun p => Algebra.pair p.1 p.2), ?_, ?_⟩,
    ha.selection.prod hb.selection ha.closed hb.closed⟩
  · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans ?_))
    rw [Finset.card_product]
    exact Nat.mul_le_mul hx hy
  · intro x
    rcases (prodType_fixed_iff ha.closed hb.closed).mp (hc.idempotent x) with
      h | ⟨u, v, h, hu, hv⟩
    · exact Finset.mem_insert.mpr (.inl h)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_product.mpr ⟨hu ▸ hx' u, hv ▸ hy' v⟩, h.symm⟩))

theorem sum (ha : CastBound a m k) (hb : CastBound b n l) :
    CastBound (sumType a b) (m + n + 2) (max 2 (max k l)) := by
  classical
  obtain ⟨xs, hx, hx'⟩ := ha.range
  obtain ⟨ys, hy, hy'⟩ := hb.range
  have hc : IsClosure (sumType a b) := closure_intersection _ _
  refine ⟨hc, ⟨insert TOP (insert ⊥ (xs.image inl ∪ ys.image inr)), ?_, ?_⟩,
    ha.selection.sum hb.selection ha.closed hb.closed⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans hx)
          (Finset.card_image_le.trans hy))))))
  · intro x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rcases (sumType_fixed_iff ha.closed hb.closed).mp (hc.idempotent x) with
      h | h | ⟨u, h, hu⟩ | ⟨v, h, hv⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨u, hu ▸ hx' u, h.symm⟩))
    · exact .inr (.inr (.inr ⟨v, hv ▸ hy' v, h.symm⟩))

theorem maybe (ha : CastBound a m k) :
    CastBound (maybeType a) (m + 3) (max 2 k) := by
  classical
  obtain ⟨xs, hx, hx'⟩ := ha.range
  have hc : IsClosure (maybeType a) := closure_intersection _ _
  refine ⟨hc, ⟨insert TOP (insert ⊥ (insert K (xs.image inr))), ?_, ?_⟩,
    ha.selection.maybe ha.closed⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans hx))))))
  · intro x
    simp only [Finset.mem_insert, Finset.mem_image]
    rcases (maybeType_fixed_iff ha.closed).mp (hc.idempotent x) with h | h | h | ⟨u, h, hu⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨u, hu ▸ hx' u, h.symm⟩))

theorem arrow (ha : CastBound a m k) (hb : CastBound b n l) :
    CastBound (TypeConstruction.arrow a b) (n ^ m) (m * l) := by
  classical
  obtain ⟨xs, hx, hx'⟩ := ha.range
  obtain ⟨ys, hy, hy'⟩ := hb.range
  refine ⟨ha.closed.arrow hb.closed, ?_,
    (hb.selection.arrow ha.closed hb.closed xs hx').mono (Nat.mul_le_mul_right _ hx)⟩
  let table (f : Behavior) (x : ↥xs) : ↥ys := ⟨app b (app f x), hy' _⟩
  let repr (t : ↥xs → ↥ys) := if h : ∃ f, table f = t then
      app (TypeConstruction.arrow a b) h.choose else ⊥
  refine ⟨Finset.univ.image repr, Finset.card_image_le.trans ?_, fun f =>
    Finset.mem_image.mpr ⟨table f, Finset.mem_univ _, ?_⟩⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
    exact (Nat.pow_le_pow_left hy _).trans
      (Nat.pow_le_pow_right ((Finset.card_pos.mpr ⟨_, hy' ⊥⟩).trans_le hy) hx)
  · have h : ∃ g, table g = table f := ⟨f, rfl⟩
    unfold repr
    rw [dite_eq_left h]
    apply Behavior.ext
    intro x
    rw [arrow_apply, arrow_apply]
    exact congrArg Subtype.val (congrFun h.choose_spec ⟨_, hx' x⟩)

end CastBound
end Hstar.TypeConstruction
