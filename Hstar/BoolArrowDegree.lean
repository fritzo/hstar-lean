module

public import Hstar.FirstOrderCost
import Hstar.UniversalAdditivity
import Hstar.ProductDegree

/-! # Exact degree of arbitrary consumers of Boolean functions -/

@[expose] public noncomputable section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior ClosedLambda

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector
local notation "B" => boolCast
local notation "A₂" => (arrow B B)

namespace BoolArrow

private def hit (p i x : Behavior) := p ≤ app B (app i x)

private theorem up {p i x y : Behavior} (h : hit p i x) (e : x ≤ y) : hit p i y :=
  LE.le.trans h (app_mono le_rfl (app_mono le_rfl e))

/-- A predicate on the Boolean diamond has either a single earliest witness
or two incomparable minimal arguments. -/
private theorem pick (p : Behavior) (s : Finset Behavior) :
    ∃ t ⊆ s, t.card ≤ 2 ∧
      (∀ i ∈ s, ∀ x, hit p i (app B x) → ∃ j ∈ t, hit p j (app B x)) ∧
      (t.card ≤ 1 ∨ ((∀ i ∈ s, ¬ hit p i ⊥) ∧
        (∃ i ∈ s, hit p i K) ∧ ∃ i ∈ s, hit p i F)) := by
  classical
  by_cases hb : ∃ i ∈ s, hit p i ⊥
  · obtain ⟨i, hi, h⟩ := hb
    exact ⟨{i}, by simpa, by simp, fun _ _ _ _ => ⟨i, by simp, up h _root_.bot_le⟩,
      .inl (by simp)⟩
  push Not at hb
  by_cases hk : ∃ i ∈ s, hit p i K
  · obtain ⟨i, hi, h⟩ := hk
    by_cases hf : ∃ j ∈ s, hit p j F
    · obtain ⟨j, hj, e⟩ := hf
      refine ⟨{i, j}, Finset.insert_subset hi (by simpa), Finset.card_le_two, ?_,
        .inr ⟨hb, ⟨i, hi, h⟩, j, hj, e⟩⟩
      intro v hv x hx
      rcases (boolCast_fixed_iff _).mp (boolCast_idempotent x) with r | r | r | r <;>
        rw [r] at hx ⊢
      · exact (hb v hv hx).elim
      · exact ⟨i, by simp, h⟩
      · exact ⟨j, by simp, e⟩
      · exact ⟨i, by simp, up h _root_.le_top⟩
    refine ⟨{i}, by simpa, by simp, ?_, .inl (by simp)⟩
    intro v hv x hx
    rcases (boolCast_fixed_iff _).mp (boolCast_idempotent x) with r | r | r | r <;>
      rw [r] at hx ⊢
    · exact (hb v hv hx).elim
    · exact ⟨i, by simp, h⟩
    · exact (hf ⟨v, hv, hx⟩).elim
    · exact ⟨i, by simp, up h _root_.le_top⟩
  by_cases hf : ∃ j ∈ s, hit p j F
  · obtain ⟨j, hj, e⟩ := hf
    refine ⟨{j}, by simpa, by simp, ?_, .inl (by simp)⟩
    intro v hv x hx
    rcases (boolCast_fixed_iff _).mp (boolCast_idempotent x) with r | r | r | r <;>
      rw [r] at hx ⊢
    · exact (hb v hv hx).elim
    · exact (hk ⟨v, hv, hx⟩).elim
    · exact ⟨j, by simp, e⟩
    · exact ⟨j, by simp, up e _root_.le_top⟩
  by_cases ht : ∃ i ∈ s, hit p i TOP
  · obtain ⟨i, hi, h⟩ := ht
    refine ⟨{i}, by simpa, by simp, ?_, .inl (by simp)⟩
    intro v hv x hx
    rcases (boolCast_fixed_iff _).mp (boolCast_idempotent x) with r | r | r | r <;>
      rw [r] at hx ⊢
    · exact (hb v hv hx).elim
    · exact (hk ⟨v, hv, hx⟩).elim
    · exact (hf ⟨v, hv, hx⟩).elim
    · exact ⟨i, by simp, h⟩
  exact ⟨∅, Finset.empty_subset _, by simp, fun v hv _ hx =>
    (ht ⟨v, hv, up hx _root_.le_top⟩).elim, .inl (by simp)⟩

private def branch := lam3 (cst B ⋆ v0 ⋆ v2 ⋆ v1)

private theorem branch_apply (u v x : Behavior) :
    app (app (app branch u) v) x = app (app (app B x) u) v := by
  unfold branch
  beta

private theorem split (g : Behavior) :
    app g (app (app branch TOP) TOP) =
      app g (app (app branch TOP) ⊥) ⊔ app g (app (app branch ⊥) TOP) := by
  have h := topBotPair_universallyAdditive (Algebra.comp g (evalAt branch))
  rw [topBotPair_sup_botTopPair, topBotPair, botTopPair] at h
  have he (u v) : app (Algebra.pair u v) branch = app (app branch u) v :=
    Algebra.pair_apply _ _ _
  simpa only [Behavior.comp_apply, evalAt_apply, he] using h

private theorem clash {y : Behavior} (hy : app B y = y) (hk : K ≤ y) (hf : F ≤ y) :
    TOP ≤ y := by
  have h := sup_le hk hf
  rw [k_sup_false] at h
  exact boolCast_join.ge.trans ((app_mono le_rfl h).trans_eq hy)

private theorem branch_le {t : Finset Behavior} {u v : Behavior}
    (hk : u ≤ app B (app (t.sup id) K)) (hf : v ≤ app B (app (t.sup id) F))
    (ht : TOP ≤ app B (app (t.sup id) TOP)) :
    app (app branch u) v ≤ app A₂ (t.sup id) := by
  apply le_of_app_le
  intro x
  rw [branch_apply, arrow_apply]
  rcases (boolCast_fixed_iff _).mp (boolCast_idempotent x) with r | r | r | r
  · rw [r, bot_apply, bot_apply]
    exact _root_.bot_le
  · rwa [r, k_apply]
  · rwa [r, falseSelector_apply]
  · rwa [r, top_apply, top_apply]

theorem consumer (g : Behavior) : JoinDegree 3 (Algebra.comp g A₂) := by
  classical
  intro s z hn
  have hb : IsClosure B := closure_boolCast
  rw [Behavior.comp_apply] at hn
  obtain ⟨u, hu, cu, eu, du⟩ := pick K s
  obtain ⟨v, hv, cv, ev, dv⟩ := pick F s
  have lift {p i x : Behavior} {t : Finset Behavior} (hi : i ∈ t) (h : hit p i x) :
      p ≤ app B (app (t.sup id) x) :=
    LE.le.trans h (app_mono le_rfl (app_mono (Finset.le_sup (f := id) hi) le_rfl))
  by_cases hc : u.card + v.card ≤ 3
  · refine ⟨u ∪ v, Finset.union_subset hu hv, (Finset.card_union_le _ _).trans hc, ?_⟩
    rw [Behavior.comp_apply]
    intro h
    apply hn
    refine (app_mono le_rfl ?_).trans h
    apply close_le_of_fixed ((hb.arrow closure_boolCast).idempotent _)
    apply Finset.sup_le
    intro i hi
    apply le_of_app_le
    intro x
    rw [arrow_apply]
    refine (app_mono (le_refl i) (hb.extensive x)).trans
      ((hb.extensive _).trans ?_)
    have keep {p} (e : ∃ j ∈ u ∪ v, hit p j (app B x)) :
        p ≤ app B (app ((u ∪ v).sup id) (app B x)) := by
      obtain ⟨j, hj, hj'⟩ := e
      exact lift hj hj'
    have k (hp : hit K i (app B x)) := keep (p := K) (by
      obtain ⟨j, hj, e⟩ := eu i hi x hp
      exact ⟨j, Finset.mem_union_left _ hj, e⟩)
    have f (hp : hit F i (app B x)) := keep (p := F) (by
      obtain ⟨j, hj, e⟩ := ev i hi x hp
      exact ⟨j, Finset.mem_union_right _ hj, e⟩)
    rcases (boolCast_fixed_iff _).mp (boolCast_idempotent (app i (app B x))) with r | r | r | r
    · rw [r]
      exact _root_.bot_le
    · rw [r]
      exact k r.ge
    · rw [r]
      exact f r.ge
    · rw [r]
      exact clash (boolCast_idempotent _) (k (_root_.le_top.trans_eq r.symm))
        (f (_root_.le_top.trans_eq r.symm))
  obtain ⟨bk, ⟨i, hi, ik⟩, j, hj, jf⟩ := du.resolve_left (by omega)
  obtain ⟨bf, ⟨m, hm, mk⟩, n, hnn, nf⟩ := dv.resolve_left (by omega)
  have full : app A₂ (s.sup id) ≤ app (app branch TOP) TOP := by
    apply le_of_app_le
    intro x
    rw [arrow_apply, branch_apply]
    rcases (boolCast_fixed_iff _).mp (boolCast_idempotent x) with r | r | r | r
    · rw [r, bot_apply, bot_apply]
      apply close_le_of_fixed boolCast_bot
      rw [Plotkin.finset_sup_app]
      apply Finset.sup_le
      intro a ha
      refine (hb.extensive (app a ⊥)).trans ?_
      rcases (boolCast_fixed_iff _).mp (boolCast_idempotent (app a ⊥)) with e | e | e | e
      · exact e.le
      · exact (bk a ha e.ge).elim
      · exact (bf a ha e.ge).elim
      · exact (bk a ha (_root_.le_top.trans_eq e.symm)).elim
    · rw [r, k_apply]
      exact _root_.le_top
    · rw [r, falseSelector_apply]
      exact _root_.le_top
    · rw [r, top_apply, top_apply]
      exact _root_.le_top
  have h : ¬ app g (app (app branch TOP) TOP) ≤ z := fun e => hn ((app_mono le_rfl full).trans e)
  rw [split, sup_le_iff] at h
  rcases not_and_or.mp h with e | e
  · refine ⟨{i, m}, Finset.insert_subset hi (by simpa), Finset.card_le_two.trans (by decide), ?_⟩
    rw [Behavior.comp_apply]
    intro he
    apply e
    refine (app_mono le_rfl (branch_le ?_ _root_.bot_le ?_)).trans he
    · exact clash (boolCast_idempotent _) (lift (by simp) ik) (lift (by simp) mk)
    · exact clash (boolCast_idempotent _) (lift (by simp) (up ik _root_.le_top))
        (lift (by simp) (up mk _root_.le_top))
  · refine ⟨{j, n}, Finset.insert_subset hj (by simpa), Finset.card_le_two.trans (by decide), ?_⟩
    rw [Behavior.comp_apply]
    intro he
    apply e
    refine (app_mono le_rfl (branch_le _root_.bot_le ?_ ?_)).trans he
    · exact clash (boolCast_idempotent _) (lift (by simp) jf) (lift (by simp) nf)
    · exact clash (boolCast_idempotent _) (lift (by simp) (up jf _root_.le_top))
        (lift (by simp) (up nf _root_.le_top))

/-- Store independent pass and error witnesses at the two selectors.
The consumer evaluates both results in sequence. -/
theorem lower {a : Behavior} {k l : Nat} (ha : FirstOrderCost k a)
    (h : ∀ g, JoinDegree l (Algebra.comp g (arrow B a))) : k + (k + 1) ≤ l := by
  obtain ⟨ι, s, u, f, cs, _, _, ef, hu⟩ := ha.pass
  obtain ⟨κ, t, w, g, ct, _, _, eg, hw⟩ := ha.error
  let p : ι ⊕ κ → Behavior := Sum.elim u (fun _ => ⊥)
  let q : ι ⊕ κ → Behavior := Sum.elim (fun _ => ⊥) w
  let v (i : ι ⊕ κ) := app (app branch (p i)) (q i)
  let d := lam1 (cst f ⋆ (v0 ⋆ cst K) ⋆ (cst g ⋆ (v0 ⋆ cst F)))
  have ed (r : Finset (ι ⊕ κ)) :
      app (Algebra.comp d (arrow B a)) (r.sup v) =
        app (app f (app a (r.sup p))) (app g (app a (r.sup q))) := by
    have hd (x) : app d x = app (app f (app x K)) (app g (app x F)) := by
      unfold d
      beta
    rw [Behavior.comp_apply, hd, arrow_apply, arrow_apply, boolCast_k, boolCast_false,
      Plotkin.finset_sup_app, Plotkin.finset_sup_app]
    simp only [v, branch_apply, boolCast_k, boolCast_false, k_apply, falseSelector_apply]
  have ep : (s.disjSum t).sup p = s.sup u := by
    rw [Finset.sup_disjSum]
    simp [p]
  have eq : (s.disjSum t).sup q = t.sup w := by
    rw [Finset.sup_disjSum]
    simp [q]
  obtain ⟨r, hr, cr, hn⟩ := (h d).indexed (s.disjSum t) v I (by
    rw [ed, ep, eq, ef, eg, Behavior.identity_apply]
    exact fun e => TestingLogic.Verdict.identity_ne_top (le_antisymm _root_.le_top e))
  rw [ed] at hn
  suffices hs : s.disjSum t ⊆ r by
    simpa only [Finset.card_disjSum, cs, ct] using (Finset.card_le_card hs).trans cr
  rintro (i | i) hi
  · by_contra e
    obtain ⟨y, hy, hy', hle⟩ := hu i (Finset.inl_mem_disjSum.mp hi)
    have hp : r.sup p ≤ y := by
      apply Finset.sup_le
      rintro (j | j) hj
      · exact hle j (Finset.inl_mem_disjSum.mp (hr hj)) (by rintro rfl; contradiction)
      · exact _root_.bot_le
    apply hn
    rw [le_bot_iff.mp ((app_mono le_rfl (close_le_of_fixed hy hp)).trans hy'), bot_apply]
    exact _root_.bot_le
  · by_contra e
    obtain ⟨y, hy, hy', hle⟩ := hw i (Finset.inr_mem_disjSum.mp hi)
    have hq : r.sup q ≤ y := by
      apply Finset.sup_le
      rintro (j | j) hj
      · exact _root_.bot_le
      · exact hle j (Finset.inr_mem_disjSum.mp (hr hj)) (by rintro rfl; contradiction)
    apply hn
    have hf := (app_mono (le_refl f) (app_mono (le_refl a)
      ((Finset.sup_mono (f := p) hr).trans_eq ep))).trans_eq ef
    exact (app_mono hf ((app_mono le_rfl (close_le_of_fixed hy hq)).trans hy')).trans_eq
      (Behavior.identity_apply _)

end BoolArrow

theorem boolArrow_consumer_iff (k : Nat) :
    (∀ g, JoinDegree k (Algebra.comp g A₂)) ↔ 3 ≤ k :=
  ⟨BoolArrow.lower FirstOrderCost.bool, fun h g => (BoolArrow.consumer g).mono h⟩

end Hstar.TypeConstruction
