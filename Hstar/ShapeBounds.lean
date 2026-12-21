module

public import Hstar.CastBound
public import Hstar.ChainSelection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Composing argument chains and output tests -/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector

variable {a b : Behavior} {m n k l : Nat}

theorem CastBound.enumerate (h : CastBound a m k) :
    ∃ f : Fin m → Behavior, ∀ x, ∃ i, f i = app a x := by
  classical
  obtain ⟨xs, hc, hx⟩ := h.range
  let e := Fintype.equivFin ↥xs
  have hl : Fintype.card ↥xs ≤ m := by simpa using hc
  let f (i : Fin m) := if hi : i.val < Fintype.card ↥xs then
    (e.symm ⟨i.val, hi⟩).val else ⊥
  refine ⟨f, fun x => ⟨Fin.castLE hl (e ⟨_, hx x⟩), ?_⟩⟩
  simp only [f, Fin.val_castLE, Fin.isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]

theorem CastBound.chains (h : CastBound a m k) : ChainCover m a := by
  obtain ⟨f, hf⟩ := h.enumerate
  refine ⟨fun i _ => f i, fun _ _ _ _ => le_rfl, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hf x
  exact ⟨i, 0, hi⟩

theorem CastBound.tests (h : CastBound a m k) : OrderTests m a := by
  obtain ⟨f, hf⟩ := h.enumerate
  refine ⟨fun i x => f i ≤ x, fun _ _ _ e u => u.trans e, ?_⟩
  intro x y hx _ hl
  obtain ⟨i, hi⟩ := hf x
  rw [hx] at hi
  exact hi.ge.trans (hl i hi.le)

theorem ChainCover.maybe (h : ChainCover m a) (ha : IsClosure a) :
    ChainCover (m + 1) (maybeType a) := by
  obtain ⟨c, hm, hc⟩ := h
  let d : Fin m ⊕ Fin 1 → Nat → Behavior := Sum.elim (fun i n => inr (c i n))
    (fun _ n => if n = 0 then ⊥ else if n = 1 then K else TOP)
  have hd (i) : Monotone (d i) := by
    cases i with
    | inl i =>
      intro u v h
      simp only [d, Sum.elim_inl]
      exact app_mono le_rfl (hm i h)
    | inr i =>
      intro u v huv
      simp only [d, Sum.elim_inr]
      by_cases he : u = v
      · rw [he]
      split_ifs <;> first | exact _root_.bot_le | exact _root_.le_top | omega
  refine ⟨d ∘ finSumFinEquiv.symm, fun i => hd _, fun x => ?_⟩
  suffices ∃ i n, d i n = app (maybeType a) x by
    obtain ⟨i, n, hi⟩ := this
    exact ⟨finSumFinEquiv i, n, by simpa using hi⟩
  have ht : IsClosure (maybeType a) := closure_intersection _ _
  rcases (maybeType_fixed_iff ha).mp (ht.idempotent x) with e | e | e | ⟨u, e, hu⟩
  · exact ⟨.inr 0, 2, e.symm⟩
  · exact ⟨.inr 0, 0, e.symm⟩
  · exact ⟨.inr 0, 1, e.symm⟩
  obtain ⟨i, n, hi⟩ := hc u
  exact ⟨.inl i, n, (congrArg inr (hi.trans hu)).trans e.symm⟩

theorem ChainCover.prod (h : ChainCover m a) (ha : IsClosure a) (hb : CastBound b n l) :
    ChainCover (m * n + 1) (prodType a b) := by
  obtain ⟨c, hm, hc⟩ := h
  obtain ⟨f, hf⟩ := hb.enumerate
  let d : Fin (m * n) ⊕ Fin 1 → Nat → Behavior :=
    Sum.elim (fun i r => Algebra.pair (c (finProdFinEquiv.symm i).1 r)
      (f (finProdFinEquiv.symm i).2)) (fun _ _ => TOP)
  have hd (i) : Monotone (d i) := by
    cases i with
    | inl i => exact fun _ _ e => app_mono (app_mono le_rfl (hm _ e)) le_rfl
    | inr => exact fun _ _ _ => le_rfl
  refine ⟨d ∘ finSumFinEquiv.symm, fun i => hd _, fun x => ?_⟩
  suffices ∃ i r, d i r = app (prodType a b) x by
    obtain ⟨i, r, hi⟩ := this
    exact ⟨finSumFinEquiv i, r, by simpa using hi⟩
  have ht : IsClosure (prodType a b) := closure_intersection _ _
  rcases (prodType_fixed_iff ha hb.closed).mp (ht.idempotent x) with e | ⟨u, v, e, hu, hv⟩
  · exact ⟨.inr 0, 0, e.symm⟩
  obtain ⟨i, r, hi⟩ := hc u
  obtain ⟨j, hj⟩ := hf v
  exact ⟨.inl (finProdFinEquiv (i, j)), r, by
    simp only [d, Sum.elim_inl, Equiv.symm_apply_apply, hi, hj, hu, hv, e]⟩

theorem OrderTests.arrow (ha : CastBound a m k) (hb : IsClosure b) (p : OrderTests l b) :
    OrderTests (m * l) (TypeConstruction.arrow a b) := by
  obtain ⟨f, hf⟩ := ha.enumerate
  obtain ⟨q, hm, hq⟩ := p
  let t (i : Fin m × Fin l) (y : Behavior) := q i.2 (app b (app y (f i.1)))
  refine ⟨t ∘ finProdFinEquiv.symm, fun i _ _ e =>
    hm _ (app_mono le_rfl (app_mono e le_rfl)), ?_⟩
  intro x y hx hy ht
  apply le_of_app_le
  intro z
  have ex := congrArg (fun g => app g z) hx
  have ey := congrArg (fun g => app g z) hy
  rw [arrow_apply] at ex ey
  rw [← ex, ← ey]
  apply hq _ _ (hb.idempotent _) (hb.idempotent _)
  intro j
  obtain ⟨i, hi⟩ := hf z
  simpa [t, hi] using ht (finProdFinEquiv (i, j))

theorem OrderTests.prod (p : OrderTests k a) (q : OrderTests l b)
    (ha : IsClosure a) (hb : IsClosure b) : OrderTests (k + l + 1) (prodType a b) := by
  obtain ⟨r, hr, hr'⟩ := p
  obtain ⟨s, hs, hs'⟩ := q
  let t : Fin k ⊕ Fin l → Behavior → Prop := Sum.elim
    (fun i x => r i (app x K)) (fun i x => s i (app x F))
  let u : Fin (k + l) ⊕ Fin 1 → Behavior → Prop :=
    Sum.elim (t ∘ finSumFinEquiv.symm) (fun _ x => TOP ≤ x)
  have ht (i) : Monotone (t i) := by
    cases i with
    | inl i => exact fun _ _ h => hr i (app_mono h le_rfl)
    | inr i => exact fun _ _ h => hs i (app_mono h le_rfl)
  have hu (i) : Monotone (u i) := by
    cases i with
    | inl => exact ht _
    | inr => exact fun _ _ h e => le_trans e h
  refine ⟨u ∘ finSumFinEquiv.symm, fun _ => hu _, ?_⟩
  intro x y hx hy h
  have he (i) : u i x → u i y := by simpa using h (finSumFinEquiv i)
  rcases (prodType_fixed_iff ha hb).mp hx with rfl | ⟨v, w, rfl, hv, hw⟩
  · exact he (.inr 0) le_rfl
  rcases (prodType_fixed_iff ha hb).mp hy with rfl | ⟨v', w', rfl, hv', hw'⟩
  · exact _root_.le_top
  refine app_mono (app_mono le_rfl (hr' _ _ hv hv' ?_)) (hs' _ _ hw hw' ?_)
  · intro i
    simpa [u, t, pair_k_apply] using he (.inl (finSumFinEquiv (.inl i)))
  · intro i
    simpa [u, t, pair_false_apply] using he (.inl (finSumFinEquiv (.inr i)))

theorem ChainCover.sum (p : ChainCover m a) (q : ChainCover n b)
    (ha : IsClosure a) (hb : IsClosure b) : ChainCover (m + n + 1) (sumType a b) := by
  obtain ⟨c, hm, hc⟩ := p
  obtain ⟨d, hn, hd⟩ := q
  let t : Fin m ⊕ Fin n → Nat → Behavior :=
    Sum.elim (fun i r => inl (c i r)) (fun i r => inr (d i r))
  let u : Fin (m + n) ⊕ Fin 1 → Nat → Behavior :=
    Sum.elim (t ∘ finSumFinEquiv.symm) (fun _ r => if r = 0 then ⊥ else TOP)
  have ht (i) : Monotone (t i) := by
    intro x y h
    cases i <;> simp only [t, Sum.elim_inl, Sum.elim_inr]
    · exact app_mono le_rfl (hm _ h)
    · exact app_mono le_rfl (hn _ h)
  have hu (i) : Monotone (u i) := by
    cases i with
    | inl => exact ht _
    | inr =>
      intro x y h
      simp only [u, Sum.elim_inr]
      split_ifs <;> first | exact _root_.bot_le | exact _root_.le_top | omega
  refine ⟨u ∘ finSumFinEquiv.symm, fun _ => hu _, fun x => ?_⟩
  suffices ∃ i r, u i r = app (sumType a b) x by
    obtain ⟨i, r, hi⟩ := this
    exact ⟨finSumFinEquiv i, r, by simpa using hi⟩
  have hs : IsClosure (sumType a b) := closure_intersection _ _
  rcases (sumType_fixed_iff ha hb).mp (hs.idempotent x) with e | e | ⟨v, e, hv⟩ | ⟨w, e, hw⟩
  · exact ⟨.inr 0, 1, e.symm⟩
  · exact ⟨.inr 0, 0, e.symm⟩
  · obtain ⟨i, r, hi⟩ := hc v
    exact ⟨.inl (finSumFinEquiv (.inl i)), r, by simp [u, t, hi, hv, e]⟩
  · obtain ⟨i, r, hi⟩ := hd w
    exact ⟨.inl (finSumFinEquiv (.inr i)), r, by simp [u, t, hi, hw, e]⟩

end Hstar.TypeConstruction
