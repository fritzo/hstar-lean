module

import Mathlib.Data.Fintype.Card
import Hstar.Pair.JoinObstruction
public import Hstar.JoinDegree
public import Hstar.TestableList
import Hstar.SelectionData
import Hstar.SeparatedFamily

/-!
# One typed list test of unbounded join degree

At length n, offer n incomplete lists. Each supplies a different cell.
The exact cast combines the cells before the totality test runs.
-/

@[expose] public noncomputable section

namespace Hstar.TestingLogic.Testable

open Observation (Behavior)
open Observation.Behavior TypeConstruction

local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

variable {α ι : Type} [DecidableEq ι] (a : Testable α) (x : α)

private def mask (cs : List ι) (s : Finset ι) : Behavior :=
  match cs with
  | [] => K
  | i :: t => inr (Algebra.pair (if i ∈ s then a.encode x else ⊥) (mask t s))

private theorem mask_fixed (hb : app a.cast ⊥ = ⊥) (cs : List ι) (s : Finset ι) :
    app (listType a.cast) (mask a x cs s) = mask a x cs s := by
  induction cs with
  | nil => exact (listType_fixed_iff _ _).mpr (.inr (.inr (.inl rfl)))
  | cons i t ih =>
    rw [mask]
    refine (listType_fixed_iff _ _).mpr (.inr (.inr (.inr ⟨_, rfl,
      (prodType_fixed_iff a.isClosure (listType_isClosure _)).mpr (.inr ⟨_, _, rfl, ?_, ih⟩)⟩)))
    split
    · exact (a.total_encode x).1
    · exact hb

private theorem mask_mono (cs : List ι) {s t : Finset ι} (h : s ⊆ t) :
    mask a x cs s ≤ mask a x cs t := by
  induction cs with
  | nil => exact le_rfl
  | cons i cs ih =>
    rw [mask, mask]
    refine app_mono le_rfl ((SeparatedFamily.pair_order _ _ _ _).mpr ⟨?_, ih⟩)
    split
    · rename_i hi
      rw [ite_eq_left (h hi)]
    · exact _root_.bot_le

private theorem mask_le (cs : List ι) (s : Finset ι) (hs : s.Nonempty)
    (y : Behavior) (hy : app (listType a.cast) y = y)
    (hl : ∀ i ∈ s, mask a x cs {i} ≤ y) : mask a x cs s ≤ y := by
  obtain ⟨j, hj⟩ := hs
  induction cs generalizing y with
  | nil => exact hl j hj
  | cons i t ih =>
    have ht := app_mono (app_mono (hl j hj) (le_refl (⊥ : Behavior))) (le_refl TOP)
    rw [mask, inr_apply, top_apply] at ht
    rcases (listType_fixed_iff _ _).mp hy with rfl | rfl | rfl | ⟨p, rfl, hp⟩
    · exact _root_.le_top
    · simp [bot_apply] at ht
    · simp [k_apply] at ht
    rw [mask]
    apply app_mono le_rfl
    rcases (prodType_fixed_iff a.isClosure (listType_isClosure _)).mp hp with
      rfl | ⟨u, v, rfl, _, hv⟩
    · exact _root_.le_top
    have he (r) (hr : r ∈ s) := (SeparatedFamily.pair_order _ _ _ _).mp
      (SelectionBound.inr_reflect _ _ (show mask a x (i :: t) {r} ≤ _ from hl r hr))
    refine (SeparatedFamily.pair_order _ _ _ _).mpr ⟨?_, ih v hv (fun r hr => (he r hr).2)⟩
    split
    · rename_i hi
      simpa using (he i hi).1
    · exact _root_.bot_le

private theorem mask_pass (cs : List ι) (s : Finset ι) :
    Passes (listTest a.test) (mask a x cs s) ↔ ∀ i ∈ cs, i ∈ s := by
  induction cs with
  | nil => exact iff_of_true (listTest_nil _) (by simp)
  | cons i t ih =>
    rw [mask, listTest_cons_iff a.isTest, ih]
    have h : ¬ Passes a.test ⊥ := by
      unfold Passes
      rw [a.test_bot]
      exact Ne.symm identity_ne_bot
    by_cases hi : i ∈ s <;> simp [hi, h, (a.total_encode x).2]

theorem list_testOn_unbounded (x : α) (hb : app a.cast ⊥ = ⊥) (k : Nat) :
    ¬ JoinDegree k (list a).testOn := by
  classical
  let s := (Finset.univ : Finset (Fin (k + 1)))
  let cs := s.toList
  let v := fun i => mask a x cs {i}
  have upper (t : Finset (Fin (k + 1))) :
      app (listType a.cast) (t.sup v) ≤ mask a x cs t := by
    refine (app_mono le_rfl (Finset.sup_le fun i hi => ?_)).trans_eq (mask_fixed a x hb cs t)
    exact mask_mono a x cs (Finset.singleton_subset_iff.mpr hi)
  have he : app (listType a.cast) (s.sup v) = mask a x cs s := by
    have hc := listType_isClosure a.cast
    exact le_antisymm (upper _) (mask_le a x cs s ⟨0, Finset.mem_univ _⟩ _ (hc.idempotent _)
      fun i hi => (Finset.le_sup (f := v) hi).trans (hc.extensive _))
  have hp : app (listTest a.test) (mask a x cs s) = I :=
    (mask_pass a x cs s).mpr fun _ _ => Finset.mem_univ _
  intro hd
  have hn : ¬ app (list a).testOn (s.sup v) ≤ ⊥ := by
    change ¬ app (Algebra.comp (listTest a.test) (listType a.cast)) _ ≤ ⊥
    rw [Behavior.comp_apply, he, hp, le_bot_iff]
    exact identity_ne_bot
  obtain ⟨t, ht, hk, ht'⟩ := hd.indexed s v ⊥ hn
  have hu : ¬ app (listTest a.test) (mask a x cs t) ≤ ⊥ :=
    fun h => ht' (((list a).testOn_apply _).le.trans ((app_mono le_rfl (upper t)).trans h))
  rcases (listTest_isTest a.test).isSemi (mask a x cs t) with h | h | h
  · exact hu h.le
  · have hst : s ⊆ t := fun i hi => (mask_pass a x cs t).mp h i (Finset.mem_toList.mpr hi)
    have : k + 1 ≤ k := by simpa [s] using (Finset.card_le_card hst).trans hk
    omega
  · have hl := app_mono (le_refl (listTest a.test)) (mask_mono a x cs ht)
    exact Verdict.identity_ne_top (le_antisymm _root_.le_top (h.ge.trans (hl.trans_eq hp)))

end Hstar.TestingLogic.Testable
