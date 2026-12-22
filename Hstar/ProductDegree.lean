module

public import Hstar.ObservationBound
public import Hstar.TestableAlgebraic
import Hstar.SeparatedFamily
import Hstar.SelectionData
public import Hstar.SelectionBound

/-! # Composing observation bounds through exact products -/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector

variable {ι : Type} {s : Finset ι} {a b : Behavior} {k l : Nat}

theorem IsClosure.sup_cast (ha : IsClosure a) (s : Finset ι) (v : ι → Behavior) :
    app a (s.sup v) = app a (s.sup fun i => app a (v i)) := by
  refine le_antisymm (app_mono le_rfl (Finset.sup_le fun i hi =>
    Finset.le_sup_of_le hi (ha.extensive _))) ?_
  exact (app_mono le_rfl (Finset.sup_le fun i hi =>
    app_mono le_rfl (Finset.le_sup hi))).trans_eq (ha.idempotent _)

theorem close_le_of_fixed {x y : Behavior}
    (hy : app a y = y) (h : x ≤ y) : app a x ≤ y :=
  (app_mono le_rfl h).trans_eq hy

theorem prod_sup (ha : IsClosure a) (hb : IsClosure b) (v : ι → Behavior)
    (u w : ι → Behavior) (hv : ∀ i ∈ s, v i = Algebra.pair (u i) (w i)) :
    app (prodType a b) (s.sup v) = Algebra.pair (app a (s.sup u)) (app b (s.sup w)) := by
  have hc : IsClosure (prodType a b) := closure_intersection _ _
  apply le_antisymm
  · refine close_le_of_fixed ((prodType_fixed_iff ha hb).mpr
      (.inr ⟨_, _, rfl, ha.idempotent _, hb.idempotent _⟩)) (Finset.sup_le fun i hi => ?_)
    rw [hv i hi, SeparatedFamily.pair_order]
    exact ⟨(Finset.le_sup hi).trans (ha.extensive _), (Finset.le_sup hi).trans (hb.extensive _)⟩
  have hl (i) (hi : i ∈ s) := (hv i hi).ge.trans
    ((Finset.le_sup (f := v) hi).trans (hc.extensive _))
  rcases (prodType_fixed_iff ha hb).mp (hc.idempotent (s.sup v)) with e | ⟨x, y, e, hx, hy⟩
  · exact _root_.le_top.trans_eq e.symm
  rw [e, SeparatedFamily.pair_order]
  have h (i) (hi : i ∈ s) := (SeparatedFamily.pair_order _ _ _ _).mp ((hl i hi).trans_eq e)
  exact ⟨close_le_of_fixed hx (Finset.sup_le fun i hi => (h i hi).1),
    close_le_of_fixed hy (Finset.sup_le fun i hi => (h i hi).2)⟩

namespace ContextDegree

theorem mono (h : ContextDegree k a) (hl : k ≤ l) : ContextDegree l a := by
  intro ι s v
  obtain ⟨d, hd, t, ht, ct, et⟩ := (h s v).context
  refine ⟨⟨d, hd, t, ht, ct.trans hl, et⟩, ?_⟩
  intro g z hn
  obtain ⟨u, hu, cu, eu⟩ := (h s v).separate g z hn
  exact ⟨u, hu, cu.trans (Nat.succ_le_succ hl), eu⟩

theorem of_fixed (ha : IsClosure a)
    (h : ∀ ⦃ι : Type⦄ (s : Finset ι) (v : ι → Behavior),
      (∀ i, app a (v i) = v i) → (∀ i ∈ s, v i ≠ TOP) →
      ObservationBound k s (fun t => app a (t.sup v))) : ContextDegree k a := by
  classical
  intro ι s v
  have he : (fun t : Finset ι => app a (t.sup v)) =
      (fun t => app a (t.sup fun i => app a (v i))) := funext fun t => ha.sup_cast t v
  rw [he]
  by_cases ht : ∃ i ∈ s, app a (v i) = TOP
  · obtain ⟨i, hi, he'⟩ := ht
    refine ObservationBound.error ?_ (Finset.singleton_subset_iff.mpr hi) (by simp) ?_
    · exact le_antisymm _root_.le_top (he'.ge.trans
        ((Finset.le_sup (f := fun i => app a (v i)) hi).trans (ha.extensive _)))
    · simp [he', show app a TOP = TOP from le_antisymm _root_.le_top (ha.extensive _)]
  exact h _ _ (fun _ => ha.idempotent _) (fun i hi e => ht ⟨i, hi, e⟩)

end ContextDegree

/-- One of two closed inputs supplies the lower endpoint of a context
whose upper endpoint gives the entire closed join. -/
def Interpolates (a x y : Behavior) : Prop :=
  ∃ d, app d TOP = app a (x ⊔ y) ∧ (app d ⊥ ≤ x ∨ app d ⊥ ≤ y)

theorem ContextDegree.of_two {a : Behavior} (ha : IsClosure a) (hs : FiniteSelection 2 a)
    (h : ∀ x y, app a x = x → app a y = y → Interpolates a x y) :
    ContextDegree 1 a := by
  classical
  apply of_fixed ha
  intro ι s v hv _
  obtain ⟨t, ht, hc, he⟩ := hs.subset ha s v
  by_cases hl : t.card ≤ 1
  · exact ObservationBound.exact_of_subset ht hl he.le
  refine ⟨?_, fun g z hn => ⟨t, ht, hc, by rwa [← he]⟩⟩
  obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (show t.card = 2 by omega)
  rw [Finset.sup_insert, Finset.sup_singleton] at he
  obtain ⟨d, hd, hu⟩ := h _ _ (hv i) (hv j)
  refine ⟨d, hd.trans he.symm, ?_⟩
  rcases hu with e | e
  · exact ⟨{i}, Finset.singleton_subset_iff.mpr (ht (by simp)), by simp, by simpa [hv] using e⟩
  · exact ⟨{j}, Finset.singleton_subset_iff.mpr (ht (by simp)), by simp, by simpa [hv] using e⟩

namespace Interpolates

variable {a x y : Behavior}

theorem symm (h : Interpolates a x y) : Interpolates a y x := by
  obtain ⟨d, hd, he⟩ := h
  exact ⟨d, by rwa [sup_comm], he.symm⟩

theorem of_le (hy : app a y = y) (h : x ≤ y) : Interpolates a x y :=
  ⟨app K y, by rw [k_apply, sup_eq_right.mpr h, hy], .inr (k_apply _ _).le⟩

theorem of_top (h : app a (x ⊔ y) = TOP) : Interpolates a x y :=
  ⟨I, (Behavior.identity_apply _).trans h.symm, .inl ((Behavior.identity_apply _).le.trans _root_.bot_le)⟩

end Interpolates

namespace ContextDegree

theorem bool : ContextDegree 1 boolCast := by
  apply of_two closure_boolCast (SelectionBound.bool.finite closure_boolCast)
  intro x y hx hy
  by_cases h : x ≤ y
  · exact .of_le hy h
  by_cases e : y ≤ x
  · exact (Interpolates.of_le hx e).symm
  apply Interpolates.of_top
  rcases (boolCast_fixed_iff _).mp hx with rfl | rfl | rfl | rfl <;>
    rcases (boolCast_fixed_iff _).mp hy with rfl | rfl | rfl | rfl <;>
    first
    | exact (h _root_.bot_le).elim
    | exact (e _root_.bot_le).elim
    | exact (h _root_.le_top).elim
    | exact (e _root_.le_top).elim
    | exact (h le_rfl).elim
    | rw [k_sup_false, boolCast_join]
    | rw [sup_comm, k_sup_false, boolCast_join]

theorem prod (sa : ContextDegree k a) (sb : ContextDegree l b)
    (ha : IsClosure a) (hb : IsClosure b) (hk : 0 < k) :
    ContextDegree (k + l) (prodType a b) := by
  apply of_fixed (closure_intersection _ _)
  intro ι s v hv ht
  let u := fun i => app (v i) K
  let w := fun i => app (v i) F
  have he (i) (hi : i ∈ s) : v i = Algebra.pair (u i) (w i) := by
    obtain ⟨x, y, e, _, _⟩ := ((prodType_fixed_iff ha hb).mp (hv i)).resolve_left (ht i hi)
    simp only [u, w, e, pair_k_apply, pair_false_apply]
  have h := (sa s u).pair (sb s w) (fun _ _ e => app_mono le_rfl (Finset.sup_mono e))
    (fun _ _ e => app_mono le_rfl (Finset.sup_mono e))
  refine h.transport (prod_sup ha hb v u w he).symm ?_ (by omega)
  intro t hts
  exact ⟨t, hts, le_max_right _ _, (prod_sup ha hb v u w fun i hi => he i (hts hi)).ge⟩

end ContextDegree
end Hstar.TypeConstruction
