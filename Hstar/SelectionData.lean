module

public import Hstar.SelectionBound
public import Hstar.TestableAlgebraic

/-!
# Selection bounds for exact algebraic types

Products combine selections of whole inputs from both projections.
Different tags in a sum already force TOP, so only one branch ever
requires a payload selection.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector

variable {k l : Nat} {a b : Behavior}

namespace SelectionBound

theorem bool : SelectionBound 2 boolCast := by
  classical
  apply of_fixed closure_boolCast
  intro ι v hv
  by_cases ht : ∃ i, v i = TOP
  · obtain ⟨i, hi⟩ := ht
    refine ⟨{i}, by simp, fun y _ h j => _root_.le_top.trans ?_⟩
    exact hi.ge.trans (h i (by simp))
  have pick (x : Behavior) : ∃ s : Finset ι, s.card ≤ 1 ∧
      ∀ i, v i = x → ∃ j ∈ s, v j = x := by
    by_cases h : ∃ i, v i = x
    · obtain ⟨i, hi⟩ := h
      exact ⟨{i}, by simp, fun _ _ => ⟨i, by simp, hi⟩⟩
    exact ⟨∅, by simp, fun i hi => (h ⟨i, hi⟩).elim⟩
  obtain ⟨s, hs, h₁⟩ := pick K
  obtain ⟨t, ht', h₂⟩ := pick F
  refine ⟨s ∪ t, (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht'), ?_⟩
  intro y _ h i
  rcases (boolCast_fixed_iff _).mp (hv i) with he | he | he | he
  · exact he.le.trans _root_.bot_le
  · obtain ⟨j, hj, hj'⟩ := h₁ i he
    exact (he.trans hj'.symm).le.trans (h j (Finset.mem_union_left _ hj))
  · obtain ⟨j, hj, hj'⟩ := h₂ i he
    exact (he.trans hj'.symm).le.trans (h j (Finset.mem_union_right _ hj))
  · exact (ht ⟨i, he⟩).elim

theorem inr_reflect (u w : Behavior) (h : inr u ≤ inr w) : u ≤ w := by
  have he := app_mono (app_mono h (le_refl I)) (le_refl I)
  simpa only [inr_apply, Behavior.identity_apply] using he

end SelectionBound

namespace SelectionAt

variable {ι : Type}

theorem prod (sa : SelectionAt ι k a) (sb : SelectionAt ι l b)
    (ha : IsClosure a) (hb : IsClosure b) :
    SelectionAt ι (max 1 (k + l)) (prodType a b) := by
  classical
  apply of_fixed (closure_intersection _ _)
  intro v hv
  by_cases ht : ∃ i, v i = TOP
  · obtain ⟨i, hi⟩ := ht
    exact ⟨{i}, by simp, fun _ _ h j => _root_.le_top.trans (hi.ge.trans (h i (by simp)))⟩
  obtain ⟨s, hs, h₁⟩ := sa (fun i => app (v i) K)
  obtain ⟨t, ht', h₂⟩ := sb (fun i => app (v i) F)
  refine ⟨s ∪ t, (Finset.card_union_le _ _).trans
    ((Nat.add_le_add hs ht').trans (le_max_right _ _)), ?_⟩
  intro y hy h i
  rcases (prodType_fixed_iff ha hb).mp hy with rfl | ⟨u, w, rfl, hu, hw⟩
  · exact _root_.le_top
  have hl := h₁ u hu (fun j hj =>
    (app_mono (h j (Finset.mem_union_left _ hj)) le_rfl).trans_eq (pair_k_apply u w)) i
  have hr := h₂ w hw (fun j hj =>
    (app_mono (h j (Finset.mem_union_right _ hj)) le_rfl).trans_eq (pair_false_apply u w)) i
  obtain ⟨x, z, he, _, _⟩ := ((prodType_fixed_iff ha hb).mp (hv i)).resolve_left
    (fun hi => ht ⟨i, hi⟩)
  rw [he, pair_k_apply] at hl
  rw [he, pair_false_apply] at hr
  rw [he]
  exact app_mono (app_mono le_rfl hl) hr

/-- A single inhabited branch needs at most one tag witness in addition
to the payload rule, and a nonempty payload selection already supplies it. -/
private theorem branch (v : ι → Behavior) (c tag : Behavior → Behavior)
    (h : SelectionAt ι k a) (hcase : ∀ i, v i = ⊥ ∨ ∃ u, v i = tag u)
    (hmono : Monotone tag) (hreflect : ∀ u w, tag u ≤ tag w → u ≤ w)
    (hupper : ∀ y, c y = y → (∃ u, tag u ≤ y) → y = TOP ∨ ∃ w, y = tag w ∧ app a w = w) :
    ∃ s : Finset ι, s.card ≤ max 1 k ∧
      ∀ y, c y = y → (∀ i ∈ s, v i ≤ y) → ∀ i, v i ≤ y := by
  classical
  by_cases hn : ∃ i u, v i = tag u
  · obtain ⟨i, u, hu⟩ := hn
    have hp (j : ι) : ∃ x, (v j = ⊥ ∧ x = ⊥) ∨ v j = tag x := by
      rcases hcase j with hb | ⟨x, he⟩
      · exact ⟨⊥, .inl ⟨hb, rfl⟩⟩
      · exact ⟨x, .inr he⟩
    choose x hx using hp
    obtain ⟨s, hs, he⟩ := h x
    let t := if ∃ j ∈ s, v j = tag (x j) then s else {i}
    have ht : t.card ≤ max 1 k := by
      unfold t
      split
      · exact hs.trans (le_max_right _ _)
      · simp
    refine ⟨t, ht, fun y hy hl j => ?_⟩
    have hg : ∃ z, tag z ≤ y := by
      unfold t at hl
      split at hl
      · rename_i hyes
        obtain ⟨p, hp', hv⟩ := hyes
        exact ⟨_, hv.ge.trans (hl p hp')⟩
      · exact ⟨u, hu.ge.trans (hl i (by simp))⟩
    rcases hupper y hy hg with rfl | ⟨w, rfl, hw⟩
    · exact _root_.le_top
    have hxs : ∀ p ∈ s, x p ≤ w := by
      intro p hp'
      rcases hx p with hbot | htag
      · exact hbot.2.le.trans _root_.bot_le
      · apply hreflect
        have hm : p ∈ t := by
          unfold t
          rw [ite_eq_left (show ∃ j ∈ s, v j = tag (x j) from ⟨p, hp', htag⟩)]
          exact hp'
        exact htag.ge.trans (hl p hm)
    rcases hx j with hbot | htag
    · exact hbot.1.le.trans _root_.bot_le
    · exact htag.le.trans (hmono (he w hw hxs j))
  · refine ⟨∅, by simp, fun _ _ _ j => ?_⟩
    exact ((hcase j).resolve_right (fun he => hn ⟨j, he⟩)).le.trans _root_.bot_le

private theorem left_le {x y : Behavior} (h : inl x ≤ y) :
    TOP ≤ app (app y TOP) ⊥ := by
  have hh := app_mono (app_mono h (le_refl TOP)) (le_refl (⊥ : Behavior))
  rwa [inl_apply, top_apply] at hh

private theorem right_le {x y : Behavior} (h : inr x ≤ y) :
    TOP ≤ app (app y ⊥) TOP := by
  have hh := app_mono (app_mono h (le_refl (⊥ : Behavior))) (le_refl TOP)
  rwa [inr_apply, top_apply] at hh

theorem sum (sa : SelectionAt ι k a) (sb : SelectionAt ι l b)
    (ha : IsClosure a) (hb : IsClosure b) :
    SelectionAt ι (max 2 (max k l)) (sumType a b) := by
  classical
  apply of_fixed (closure_intersection _ _)
  intro v hv
  have cases' (i : ι) := (sumType_fixed_iff ha hb).mp (hv i)
  by_cases ht : ∃ i, v i = TOP
  · obtain ⟨i, hi⟩ := ht
    exact ⟨{i}, by simp, fun _ _ h _ => _root_.le_top.trans (hi.ge.trans (h i (by simp)))⟩
  by_cases hl : ∃ i u, v i = inl u
  · by_cases hr : ∃ j w, v j = inr w
    · obtain ⟨i, u, hu⟩ := hl
      obtain ⟨j, w, hw⟩ := hr
      refine ⟨{i, j}, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
      intro y hy h _
      have h₁ := left_le (hu.ge.trans (h i (by simp)))
      have h₂ := right_le (hw.ge.trans (h j (by simp)))
      rcases (sumType_fixed_iff ha hb).mp hy with rfl | rfl | ⟨x, rfl, _⟩ | ⟨x, rfl, _⟩
      · exact _root_.le_top
      · simp [bot_apply] at h₁
      · simp [inl_apply, bot_apply] at h₂
      · simp [inr_apply, bot_apply] at h₁
    have hcase (i : ι) : v i = ⊥ ∨ ∃ u, v i = inl u := by
      rcases cases' i with h | h | ⟨x, h, _⟩ | ⟨x, h, _⟩
      · exact (ht ⟨i, h⟩).elim
      · exact .inl h
      · exact .inr ⟨x, h⟩
      · exact (hr ⟨i, x, h⟩).elim
    have reflect (u w : Behavior) (h : inl u ≤ inl w) : u ≤ w := by
      have he := app_mono (app_mono h (le_refl I)) (le_refl I)
      simpa only [inl_apply, Behavior.identity_apply] using he
    have upper (y : Behavior) (hy : app (sumType a b) y = y) (h : ∃ u, inl u ≤ y) :
        y = TOP ∨ ∃ w, y = inl w ∧ app a w = w := by
      obtain ⟨u, hu⟩ := h
      have he := left_le hu
      rcases (sumType_fixed_iff ha hb).mp hy with ht' | rfl | hx | ⟨x, rfl, _⟩
      · exact .inl ht'
      · simp [bot_apply] at he
      · exact .inr hx
      · simp [inr_apply, bot_apply] at he
    obtain ⟨s, hs, he⟩ := branch v _ inl sa hcase (fun _ _ h => app_mono le_rfl h) reflect upper
    exact ⟨s, by omega, he⟩
  have hcase (i : ι) : v i = ⊥ ∨ ∃ u, v i = inr u := by
    rcases cases' i with h | h | ⟨x, h, _⟩ | ⟨x, h, _⟩
    · exact (ht ⟨i, h⟩).elim
    · exact .inl h
    · exact (hl ⟨i, x, h⟩).elim
    · exact .inr ⟨x, h⟩
  have upper (y : Behavior) (hy : app (sumType a b) y = y) (h : ∃ u, inr u ≤ y) :
      y = TOP ∨ ∃ w, y = inr w ∧ app b w = w := by
    obtain ⟨u, hu⟩ := h
    have he := right_le hu
    rcases (sumType_fixed_iff ha hb).mp hy with ht' | rfl | ⟨x, rfl, _⟩ | hx
    · exact .inl ht'
    · simp [bot_apply] at he
    · simp [inl_apply, bot_apply] at he
    · exact .inr hx
  obtain ⟨s, hs, he⟩ := branch v _ inr sb hcase (fun _ _ h => app_mono le_rfl h) SelectionBound.inr_reflect upper
  exact ⟨s, by omega, he⟩

theorem maybe (sa : SelectionAt ι k a) (ha : IsClosure a) :
    SelectionAt ι (max 2 k) (maybeType a) := by
  classical
  apply of_fixed (closure_intersection _ _)
  intro v hv
  have cases' (i : ι) := (maybeType_fixed_iff ha).mp (hv i)
  by_cases ht : ∃ i, v i = TOP
  · obtain ⟨i, hi⟩ := ht
    exact ⟨{i}, by simp, fun _ _ h _ => _root_.le_top.trans (hi.ge.trans (h i (by simp)))⟩
  by_cases hl : ∃ i, v i = K
  · obtain ⟨i, hi⟩ := hl
    by_cases hr : ∃ j w, v j = inr w
    · obtain ⟨j, w, hw⟩ := hr
      refine ⟨{i, j}, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
      intro y hy h _
      have he := ((refine_fixed_iff closure_maybeCast).mp hy).1
      have hk := hi.ge.trans (h i (by simp))
      have hu : inr ⊥ ≤ y := (app_mono le_rfl _root_.bot_le).trans (hw.ge.trans (h j (by simp)))
      exact _root_.le_top.trans (maybeCast_mixed.ge.trans
        ((app_mono le_rfl (sup_le hk hu)).trans_eq he))
    refine ⟨{i}, by simp, fun y _ h j => ?_⟩
    rcases cases' j with hh | hh | hh | ⟨x, hh, _⟩
    · exact (ht ⟨j, hh⟩).elim
    · exact hh.le.trans _root_.bot_le
    · exact hh.le.trans (hi.ge.trans (h i (by simp)))
    · exact (hr ⟨j, x, hh⟩).elim
  have hcase (i : ι) : v i = ⊥ ∨ ∃ u, v i = inr u := by
    rcases cases' i with h | h | h | ⟨x, h, _⟩
    · exact (ht ⟨i, h⟩).elim
    · exact .inl h
    · exact (hl ⟨i, h⟩).elim
    · exact .inr ⟨x, h⟩
  have upper (y : Behavior) (hy : app (maybeType a) y = y) (h : ∃ u, inr u ≤ y) :
      y = TOP ∨ ∃ w, y = inr w ∧ app a w = w := by
    obtain ⟨u, hu⟩ := h
    have he := right_le hu
    rcases (maybeType_fixed_iff ha).mp hy with ht' | rfl | rfl | hx
    · exact .inl ht'
    · simp [bot_apply] at he
    · simp [k_apply] at he
    · exact .inr hx
  obtain ⟨s, hs, he⟩ := branch v _ inr sa hcase (fun _ _ h => app_mono le_rfl h) SelectionBound.inr_reflect upper
  exact ⟨s, by omega, he⟩

end SelectionAt

namespace SelectionBound

theorem prod (sa : SelectionBound k a) (sb : SelectionBound l b)
    (ha : IsClosure a) (hb : IsClosure b) :
    SelectionBound (max 1 (k + l)) (prodType a b) :=
  fun {ι} => SelectionAt.prod (@sa ι) (@sb ι) ha hb

theorem sum (sa : SelectionBound k a) (sb : SelectionBound l b)
    (ha : IsClosure a) (hb : IsClosure b) :
    SelectionBound (max 2 (max k l)) (sumType a b) :=
  fun {ι} => SelectionAt.sum (@sa ι) (@sb ι) ha hb

theorem maybe (sa : SelectionBound k a) (ha : IsClosure a) :
    SelectionBound (max 2 k) (maybeType a) :=
  fun {ι} => SelectionAt.maybe (@sa ι) ha

end SelectionBound
end Hstar.TypeConstruction
