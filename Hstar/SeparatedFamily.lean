module

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
public import Hstar.SelectionBound
public import Hstar.TestableAlgebraic
import Hstar.SelectionData
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

/-!
# Lower bounds for selection by closed upper bounds

Each omitted index has its own closed separator. Products add the
families, using TOP in the untested coordinate of each separator.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector

def SeparatedFamily (n : Nat) (a : Behavior) : Prop :=
  ∃ v y : Fin n → Behavior, (∀ i, app a (y i) = y i) ∧ ∀ i j, v i ≤ y j ↔ i ≠ j

namespace SeparatedFamily

variable {k l : Nat} {a b : Behavior}

theorem lowerAt (h : SeparatedFamily k a) (hs : SelectionAt (Fin k) l a) : k ≤ l := by
  obtain ⟨v, y, hy, hv⟩ := h
  obtain ⟨s, hc, he⟩ := hs v
  have hu : Finset.univ ⊆ s := by
    intro i _
    by_contra hi
    have hb := he _ (hy i) (fun j hj => (hv j i).mpr (by rintro rfl; contradiction)) i
    exact (hv i i).mp hb rfl
  simpa using (Finset.card_le_card hu).trans hc

theorem lower (h : SeparatedFamily k a) (hs : SelectionBound l a) : k ≤ l :=
  h.lowerAt (@hs _)

/-- A finite counterexample to every smaller selection budget, even
when correctness is only required for equality of the cast outputs. -/
theorem essential (h : SeparatedFamily k a) (ha : IsClosure a) :
    ∃ v : Fin k → Behavior, ∀ s : Finset (Fin k),
      app a (s.sup v) = app a (Finset.univ.sup v) → s = Finset.univ := by
  obtain ⟨v, y, hy, hv⟩ := h
  refine ⟨v, fun s hs => Finset.eq_univ_of_forall fun i => ?_⟩
  by_contra hi
  have hl : s.sup v ≤ y i :=
    Finset.sup_le fun j hj => (hv j i).mpr (by rintro rfl; contradiction)
  have hu : v i ≤ Finset.univ.sup v := Finset.le_sup (Finset.mem_univ i)
  exact (hv i i).mp (hu.trans ((ha.extensive _).trans
    (hs.ge.trans ((app_mono le_rfl hl).trans_eq (hy i))))) rfl

theorem zero (a : Behavior) : SeparatedFamily 0 a :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem two {x y : Behavior} (hx : app a x = x) (hy : app a y = y)
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) : SeparatedFamily 2 a := by
  refine ⟨fun i => if i = 0 then x else y, fun i => if i = 0 then y else x, ?_, ?_⟩
  · intro i
    dsimp only
    split <;> assumption
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy, hyx]

theorem bool : SeparatedFamily 2 boolCast := by
  apply two ((boolCast_fixed_iff K).mpr (.inr (.inl rfl)))
    ((boolCast_fixed_iff F).mpr (.inr (.inr (.inl rfl))))
  · intro h
    have hh := app_mono (app_mono h (le_refl TOP)) (le_refl (⊥ : Behavior))
    simp [k_apply, falseSelector_apply] at hh
  · intro h
    have hh := app_mono (app_mono h (le_refl (⊥ : Behavior))) (le_refl TOP)
    simp [k_apply, falseSelector_apply] at hh

theorem pair_order (x y u w : Behavior) :
    Algebra.pair x y ≤ Algebra.pair u w ↔ x ≤ u ∧ y ≤ w := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => app_mono (app_mono le_rfl h.1) h.2⟩
  · simpa only [pair_k_apply] using app_mono h (le_refl K)
  · simpa only [pair_false_apply] using app_mono h (le_refl F)

theorem prod (sa : SeparatedFamily k a) (sb : SeparatedFamily l b)
    (ha : IsClosure a) (hb : IsClosure b) : SeparatedFamily (k + l) (prodType a b) := by
  obtain ⟨v, y, hy, hv⟩ := sa
  obtain ⟨w, z, hz, hw⟩ := sb
  let f : Fin k ⊕ Fin l → Behavior := Sum.elim (fun i => Algebra.pair (v i) ⊥)
    (fun j => Algebra.pair ⊥ (w j))
  let g : Fin k ⊕ Fin l → Behavior := Sum.elim (fun i => Algebra.pair (y i) TOP)
    (fun j => Algebra.pair TOP (z j))
  have hg (i) : app (prodType a b) (g i) = g i := by
    apply (prodType_fixed_iff ha hb).mpr
    cases i with
    | inl i => exact .inr ⟨_, _, rfl, hy i, le_antisymm _root_.le_top (hb.extensive _)⟩
    | inr j => exact .inr ⟨_, _, rfl, le_antisymm _root_.le_top (ha.extensive _), hz j⟩
  have hf (i j) : f i ≤ g j ↔ i ≠ j := by
    cases i <;> cases j <;> simp [f, g, pair_order, hv, hw]
  exact ⟨f ∘ finSumFinEquiv.symm, g ∘ finSumFinEquiv.symm, fun _ => hg _,
    fun i j => (hf _ _).trans (not_congr finSumFinEquiv.symm.injective.eq_iff)⟩

theorem lift (h : SeparatedFamily k a) (f : Behavior → Behavior)
    (hf : ∀ x y, f x ≤ f y ↔ x ≤ y) (hc : ∀ y, app a y = y → app b (f y) = f y) :
    SeparatedFamily k b := by
  obtain ⟨v, y, hy, hv⟩ := h
  exact ⟨f ∘ v, f ∘ y, fun i => hc _ (hy i), fun i j => (hf _ _).trans (hv i j)⟩

theorem maybe (h : SeparatedFamily k a) (ha : IsClosure a) :
    SeparatedFamily k (maybeType a) :=
  h.lift inr (fun x y => ⟨SelectionBound.inr_reflect x y, fun e => app_mono le_rfl e⟩)
    fun y hy => (maybeType_fixed_iff ha).mpr (.inr (.inr (.inr ⟨y, rfl, hy⟩)))

end SeparatedFamily
end Hstar.TypeConstruction
