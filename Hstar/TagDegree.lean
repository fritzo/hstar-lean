module

import Hstar.SelectionData
public import Hstar.ObservationBound
public import Hstar.TestableAlgebraic
import Hstar.ProductDegree

/-! # Observation bounds for tagged data -/

@[expose] public section

namespace Hstar.TypeConstruction.ContextDegree

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

variable {ι : Type} {s : Finset ι} {v : ι → Behavior} {k l : Nat} {a b : Behavior}

structure TagLaw (a b f : Behavior) : Prop where
  reflect : ∀ u w, app f u ≤ app f w → u ≤ w
  closed : ∀ u, app a u = u → app b (app f u) = app f u
  upper : ∀ y, app b y = y → (∃ u, app f u ≤ y) → y = TOP ∨ ∃ w, y = app f w ∧ app a w = w

theorem TagLaw.image {f : Behavior} (h : TagLaw a b f) (ha : IsClosure a) (hb : IsClosure b)
    (u : ι → Behavior) (hn : s.Nonempty) :
    app b (s.sup fun i => app f (u i)) = app f (app a (s.sup u)) := by
  refine le_antisymm (close_le_of_fixed (h.closed _ (ha.idempotent _))
    (Finset.sup_le fun i hi => app_mono le_rfl ((Finset.le_sup hi).trans (ha.extensive _)))) ?_
  obtain ⟨i, hi⟩ := hn
  have hl (j) (hj : j ∈ s) := (Finset.le_sup (f := fun r => app f (u r)) hj).trans (hb.extensive _)
  rcases h.upper _ (hb.idempotent _) ⟨_, hl i hi⟩ with e | ⟨w, e, hw⟩
  · exact _root_.le_top.trans_eq e.symm
  rw [e]
  exact app_mono le_rfl (close_le_of_fixed hw (Finset.sup_le fun j hj =>
    h.reflect _ _ ((hl j hj).trans_eq e)))

/-- Once a tag occurs, the absent inputs contribute nothing. A payload
witness using no indices can be replaced by any occurrence of the tag. -/
private theorem tagged (sa : ContextDegree k a) (ha : IsClosure a) (hb : IsClosure b)
    (hk : 0 < k) {f : Behavior} (law : TagLaw a b f)
    (hs : ∃ i ∈ s, ∃ u, v i = app f u)
    (hv : ∀ i ∈ s, v i = ⊥ ∨ ∃ u, v i = app f u) :
    ObservationBound k s (fun t => app b (t.sup v)) := by
  classical
  let r := s.filter fun i => ∃ u, v i = app f u
  have hrs : r ⊆ s := Finset.filter_subset _ _
  have hr : r.Nonempty := by
    obtain ⟨i, hi, he⟩ := hs
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
  have he (i) : ∃ u, i ∈ r → v i = app f u := by
    by_cases h : i ∈ r
    · obtain ⟨u, e⟩ := (Finset.mem_filter.mp h).2
      exact ⟨u, fun _ => e⟩
    exact ⟨⊥, fun e => (h e).elim⟩
  choose u eu using he
  have le (t : Finset ι) (ht : t ⊆ r) (hn : t.Nonempty) :
      app f (app a (t.sup u)) ≤ app b (t.sup v) := by
    rw [← law.image ha hb u hn]
    exact app_mono le_rfl (Finset.sup_le fun j hj =>
      Finset.le_sup_of_le hj (eu j (ht hj)).ge)
  refine ((sa r u).map f).transport (le_antisymm
    ((le r (Finset.Subset.refl _) hr).trans (app_mono le_rfl (Finset.sup_mono hrs))) ?_) ?_ hk
  · refine close_le_of_fixed (law.closed _ (ha.idempotent _)) (Finset.sup_le fun i hi => ?_)
    rcases hv i hi with e | h
    · exact e.le.trans _root_.bot_le
    have hi' : i ∈ r := Finset.mem_filter.mpr ⟨hi, h⟩
    exact (eu i hi').le.trans (app_mono le_rfl ((Finset.le_sup hi').trans (ha.extensive _)))
  · intro t ht
    rcases t.eq_empty_or_nonempty with rfl | hn
    · obtain ⟨i, hi⟩ := hr
      have h := Finset.singleton_subset_iff.mpr hi
      exact ⟨{i}, h.trans hrs, by simp, (app_mono le_rfl
        (app_mono le_rfl (Finset.sup_mono (Finset.empty_subset _)))).trans
          (le _ h (Finset.singleton_nonempty _))⟩
    exact ⟨t, ht.trans hrs, le_max_right _ _, le _ ht hn⟩

private theorem mixed (hk : 0 < k) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (he : TOP ≤ app b (v i ⊔ v j)) : ObservationBound k s (fun t => app b (t.sup v)) := by
  classical
  have top (t : Finset ι) (h : i ∈ t) (h' : j ∈ t) : app b (t.sup v) = TOP :=
    le_antisymm _root_.le_top (he.trans (app_mono le_rfl (sup_le (Finset.le_sup h) (Finset.le_sup h'))))
  exact ObservationBound.error (top s hi hj)
    (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
    ((Finset.card_insert_le _ _).trans (by simp; omega)) (top _ (by simp) (by simp))

private theorem tag_mixed {c x y : Behavior} (hb : IsClosure b)
    (h : ∀ z, app b z = z → app c z = z) (e : app c x = TOP) (hl : x ≤ y) :
    TOP ≤ app b y :=
  e.ge.trans (close_le_of_fixed (h _ (hb.idempotent _)) (hl.trans (hb.extensive _)))

private theorem empty (h : ∀ i ∈ s, v i = ⊥) (b : Behavior) (k : Nat) :
    ObservationBound k s (fun t => app b (t.sup v)) :=
  ObservationBound.exact_of_subset (Finset.empty_subset _) (by simp)
    (app_mono le_rfl (Finset.sup_le fun i hi => (h i hi).le.trans _root_.bot_le))

private theorem right {x y : Behavior} (h : inr x ≤ y) : TOP ≤ app (app y ⊥) TOP := by
  have hh := app_mono (app_mono h (le_refl (⊥ : Behavior))) (le_refl TOP)
  rwa [inr_apply, top_apply] at hh

theorem TagLaw.maybe (ha : IsClosure a) :
    TagLaw a (maybeType a) (Algebra.denote .inr) := by
  refine ⟨SelectionBound.inr_reflect,
    fun u hu => (maybeType_fixed_iff ha).mpr (.inr (.inr (.inr ⟨u, rfl, hu⟩))), ?_⟩
  rintro y hy ⟨u, h⟩
  have he := right h
  rcases (maybeType_fixed_iff ha).mp hy with e | rfl | rfl | e
  · exact .inl e
  · simp [bot_apply] at he
  · simp [k_apply] at he
  · exact .inr e

theorem TagLaw.left (ha : IsClosure a) (hb : IsClosure b) :
    TagLaw a (sumType a b) (Algebra.denote .inl) := by
  refine ⟨?_, fun u hu => (sumType_fixed_iff ha hb).mpr (.inr (.inr (.inl ⟨u, rfl, hu⟩))), ?_⟩
  · intro u w he
    change inl u ≤ inl w at he
    simpa only [inl_apply, Behavior.identity_apply] using
      app_mono (app_mono he (le_refl I)) (le_refl I)
  · rintro y hy ⟨u, h⟩
    change inl u ≤ y at h
    have he := app_mono (app_mono h (le_refl TOP)) (le_refl (⊥ : Behavior))
    rw [inl_apply, top_apply] at he
    rcases (sumType_fixed_iff ha hb).mp hy with e | rfl | e | ⟨w, rfl, _⟩
    · exact .inl e
    · simp [bot_apply] at he
    · exact .inr e
    · simp [inr_apply, bot_apply] at he

theorem TagLaw.right (ha : IsClosure a) (hb : IsClosure b) :
    TagLaw b (sumType a b) (Algebra.denote .inr) := by
  refine ⟨SelectionBound.inr_reflect,
    fun w hw => (sumType_fixed_iff ha hb).mpr (.inr (.inr (.inr ⟨w, rfl, hw⟩))), ?_⟩
  rintro y hy ⟨u, h⟩
  have he := ContextDegree.right h
  rcases (sumType_fixed_iff ha hb).mp hy with e | rfl | ⟨w, rfl, _⟩ | e
  · exact .inl e
  · simp [bot_apply] at he
  · simp [inl_apply, bot_apply] at he
  · exact .inr e

theorem maybe (sa : ContextDegree k a) (ha : IsClosure a) (hk : 0 < k) :
    ContextDegree k (maybeType a) := by
  have hb : IsClosure (maybeType a) := closure_intersection _ _
  apply of_fixed hb
  intro ι s v hv ht
  have cases' (i) (hi : i ∈ s) := ((maybeType_fixed_iff ha).mp (hv i)).resolve_left (ht i hi)
  by_cases hl : ∃ i ∈ s, v i = K
  · obtain ⟨i, hi, ei⟩ := hl
    by_cases hr : ∃ j ∈ s, ∃ w, v j = inr w
    · obtain ⟨j, hj, w, ej⟩ := hr
      exact mixed hk hi hj (tag_mixed hb (fun _ h => ((refine_fixed_iff closure_maybeCast).mp h).1)
        maybeCast_mixed (sup_le_sup ei.ge ((app_mono le_rfl _root_.bot_le).trans ej.ge)))
    refine ObservationBound.exact_of_subset (Finset.singleton_subset_iff.mpr hi)
      (by rw [Finset.card_singleton]; exact hk) (app_mono le_rfl (Finset.sup_le fun j hj => ?_))
    rw [Finset.sup_singleton, ei]
    rcases cases' j hj with e | e | ⟨x, e, _⟩
    · exact e.le.trans _root_.bot_le
    · exact e.le
    · exact (hr ⟨j, hj, x, e⟩).elim
  have hcase (i) (hi : i ∈ s) : v i = ⊥ ∨ ∃ u, v i = inr u := by
    rcases cases' i hi with e | e | ⟨x, e, _⟩
    · exact .inl e
    · exact (hl ⟨i, hi, e⟩).elim
    · exact .inr ⟨x, e⟩
  by_cases hr : ∃ j ∈ s, ∃ w, v j = inr w
  · exact tagged sa ha hb hk (TagLaw.maybe ha) hr hcase
  exact empty (fun i hi => (hcase i hi).resolve_right fun e => hr ⟨i, hi, e⟩) _ _

theorem sum (sa : ContextDegree k a) (sb : ContextDegree l b)
    (ha : IsClosure a) (hb : IsClosure b) (hk : 0 < k) :
    ContextDegree (max k l) (sumType a b) := by
  have hc : IsClosure (sumType a b) := closure_intersection _ _
  apply of_fixed hc
  intro ι s v hv ht
  have hp : 0 < max k l := hk.trans_le (le_max_left _ _)
  have cases' (i) (hi : i ∈ s) := ((sumType_fixed_iff ha hb).mp (hv i)).resolve_left (ht i hi)
  by_cases hl : ∃ i ∈ s, ∃ u, v i = inl u
  · by_cases hr : ∃ j ∈ s, ∃ w, v j = inr w
    · obtain ⟨i, hi, u, ei⟩ := hl
      obtain ⟨j, hj, w, ej⟩ := hr
      have h₁ : inl ⊥ ≤ v i := (app_mono le_rfl _root_.bot_le).trans ei.ge
      have h₂ : inr ⊥ ≤ v j := (app_mono le_rfl _root_.bot_le).trans ej.ge
      exact mixed hp hi hj (tag_mixed hc (fun _ h =>
        ((refine_fixed_iff closure_sumCast).mp h).1) sumCast_mixed (sup_le_sup h₁ h₂))
    refine tagged (sa.mono (le_max_left _ _)) ha hc hp (TagLaw.left ha hb) hl ?_
    · intro i hi
      rcases cases' i hi with e | ⟨u, e, _⟩ | ⟨w, e, _⟩
      · exact .inl e
      · exact .inr ⟨u, e⟩
      · exact (hr ⟨i, hi, w, e⟩).elim
  have hcase (i) (hi : i ∈ s) : v i = ⊥ ∨ ∃ u, v i = inr u := by
    rcases cases' i hi with e | ⟨u, e, _⟩ | ⟨w, e, _⟩
    · exact .inl e
    · exact (hl ⟨i, hi, u, e⟩).elim
    · exact .inr ⟨w, e⟩
  by_cases hr : ∃ i ∈ s, ∃ u, v i = inr u
  · exact tagged (sb.mono (le_max_right _ _)) hb hc hp (TagLaw.right ha hb) hr hcase
  exact empty (fun i hi => (hcase i hi).resolve_right fun e => hr ⟨i, hi, e⟩) _ _

end Hstar.TypeConstruction.ContextDegree
