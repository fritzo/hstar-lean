module

import Hstar.ArrowDegree
public import Hstar.JoinDegree
public import Hstar.TestableAlgebraic
import Hstar.ProductDegree

/-!
# Lower bounds witnessed by one additive observer

The whole family produces a specified result. For each omitted index a
closed upper bound of all other inputs gives a smaller observed result.
Additivity transfers the lower bound to the cast itself.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable ClosedLambda

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

def CostWitness (k : Nat) (a good bad : Behavior) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (v : ι → Behavior) (g : Behavior),
    s.card = k ∧ 0 < k ∧ JoinDegree 1 g ∧ app g (app a (s.sup v)) = good ∧
    ∀ i ∈ s, ∃ y, app a y = y ∧ app g y ≤ bad ∧ ∀ j ∈ s, j ≠ i → v j ≤ y

namespace CostWitness

variable {k l : Nat} {a b good bad : Behavior}

theorem lower (h : CostWitness k a good bad) (hne : ¬ good ≤ bad)
    (hd : JoinDegree l a) : k ≤ l := by
  obtain ⟨ι, s, v, g, hc, _, hg, he, hu⟩ := h
  have h' := hg.comp hd
  rw [one_mul] at h'
  obtain ⟨t, ht, ct, hn⟩ := h'.indexed s v bad (by rwa [Behavior.comp_apply, he])
  rw [Behavior.comp_apply] at hn
  have hs : s ⊆ t := by
    intro i hi
    by_contra hm
    obtain ⟨y, hy, hy', hub⟩ := hu i hi
    apply hn
    refine (app_mono le_rfl (close_le_of_fixed hy (Finset.sup_le fun j hj => ?_))).trans hy'
    exact hub j (ht hj) (by rintro rfl; contradiction)
  exact hc.ge.trans ((Finset.card_le_card hs).trans ct)

/-- Two passing values that clash produce both the one-input pass
and the two-input error witnesses. -/
theorem atom {x y g : Behavior} (hg : JoinDegree 1 g)
    (hx : app a x = x) (hy : app a y = y) (hm : app a (x ⊔ y) = TOP)
    (hb : app a ⊥ = ⊥) (gb : app g ⊥ = ⊥) (gt : app g TOP = TOP)
    (gx : app g x = I) (gy : app g y = I) :
    CostWitness 1 a I ⊥ ∧ CostWitness 2 a TOP I := by
  constructor
  · refine ⟨Unit, {()}, fun _ => x, g, by simp, by decide, hg, by simp [hx, gx], ?_⟩
    exact fun i _ => ⟨⊥, hb, gb.le, fun j _ h => (h (Subsingleton.elim _ _)).elim⟩
  refine ⟨Bool, {true, false}, fun i => if i then x else y, g, by simp, by decide, hg,
    by simp [Finset.sup_insert, hm, gt], ?_⟩
  intro i _
  cases i
  · exact ⟨x, hx, gx.le, fun j _ h => by cases j <;> simp_all⟩
  · exact ⟨y, hy, gy.le, fun j _ h => by cases j <;> simp_all⟩

theorem prod (sa : CostWitness k a I ⊥) (sb : CostWitness l b good bad)
    (ha : IsClosure a) (hb : IsClosure b) :
    CostWitness (k + l) (prodType a b) good bad := by
  obtain ⟨ι, s, u, f, cs, hk, _, ef, hu⟩ := sa
  obtain ⟨κ, t, w, g, ct, _, _, eg, hw⟩ := sb
  let p : ι ⊕ κ → Behavior := Sum.elim u (fun _ => ⊥)
  let q : ι ⊕ κ → Behavior := Sum.elim (fun _ => ⊥) w
  let v (i : ι ⊕ κ) := Algebra.pair (p i) (q i)
  let r := lam2 (cst f ⋆ v1 ⋆ (cst g ⋆ v0))
  have er (x y) : app (evalAt r) (Algebra.pair x y) = app (app f x) (app g y) := by
    rw [evalAt_apply, show app (Algebra.pair x y) r = app (app r x) y from Algebra.pair_apply _ _ _]
    unfold r
    beta
  refine ⟨ι ⊕ κ, s.disjSum t, v, evalAt r, by rw [Finset.card_disjSum, cs, ct], by omega,
    JoinDegree.evalAt_degree _, ?_, ?_⟩
  · have ep : (s.disjSum t).sup p = s.sup u := by
      rw [Finset.sup_disjSum]
      simp [p]
    have eq : (s.disjSum t).sup q = t.sup w := by
      rw [Finset.sup_disjSum]
      simp [q]
    rw [prod_sup ha hb v p q (fun _ _ => rfl), ep, eq, er, ef, eg, Behavior.identity_apply]
  rintro (i | i) hi
  · obtain ⟨y, hy, hy', h⟩ := hu i (Finset.inl_mem_disjSum.mp hi)
    refine ⟨Algebra.pair y (app b (t.sup w)), (prodType_fixed_iff ha hb).mpr
      (.inr ⟨_, _, rfl, hy, hb.idempotent _⟩), ?_, ?_⟩
    · rw [er, le_bot_iff.mp hy', bot_apply]
      exact _root_.bot_le
    rintro (j | j) hj hji
    · exact app_mono (app_mono le_rfl (h j (Finset.inl_mem_disjSum.mp hj)
        fun e => hji (congrArg Sum.inl e))) _root_.bot_le
    · exact app_mono (app_mono le_rfl _root_.bot_le)
        ((Finset.le_sup (f := w) (Finset.inr_mem_disjSum.mp hj)).trans (hb.extensive _))
  · obtain ⟨y, hy, hy', h⟩ := hw i (Finset.inr_mem_disjSum.mp hi)
    refine ⟨Algebra.pair (app a (s.sup u)) y, (prodType_fixed_iff ha hb).mpr
      (.inr ⟨_, _, rfl, ha.idempotent _, hy⟩), ?_, ?_⟩
    · rwa [er, ef, Behavior.identity_apply]
    rintro (j | j) hj hji
    · exact app_mono (app_mono le_rfl
        ((Finset.le_sup (f := u) (Finset.inl_mem_disjSum.mp hj)).trans (ha.extensive _))) _root_.bot_le
    · exact app_mono (app_mono le_rfl _root_.bot_le)
        (h j (Finset.inr_mem_disjSum.mp hj) fun e => hji (congrArg Sum.inr e))

end CostWitness
end Hstar.TypeConstruction
