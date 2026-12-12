module

public import Hstar.GuardedExport
import Mathlib.Data.Set.Finite.Basic
public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.FiniteRange

/-! # Total data in the completed model -/

@[expose] public noncomputable section

namespace Hstar

open Observation Observation.Behavior TestingLogic
open Completion (embed)

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

theorem TestingLogic.Testable.completed_total_iff {α : Type} (a : Testable α)
    (hd : ∀ x y, a.encode x ≤ a.encode y → x = y) (X : Completion) :
    Completion.app (embed a.cast) X = X ∧ Completion.app (embed a.test) X = embed I ↔
      ∃ v, X = embed (a.encode v) := by
  constructor
  · rintro ⟨hc, ht⟩
    have hf : (Set.range (app a.test)).Finite := by
      refine (show Set.Finite ({⊥, I, TOP} : Set Behavior) by simp).subset ?_
      rintro _ ⟨x, rfl⟩
      exact a.isTest.isSemi x
    obtain ⟨w, hw⟩ := Completion.app_of_finite_range a.test hf X
    have hval (z : Completion.Below X) (hz : w.val ≤ z.val) :
        ∃ v, app a.cast z.val = a.encode v := by
      apply (a.total_iff _).mp
      refine ⟨a.isClosure.idempotent _, le_antisymm ?_ ?_⟩
      · have hu := (Completion.embed_app_le (le_refl (embed a.cast)) z.property).trans hc.le
        exact (Completion.embed_le_iff _ _).mp
          ((Completion.embed_app_le le_rfl hu).trans ht.le)
      · exact ((Completion.embed_le_iff _ _).mp (ht.symm.trans hw).le).trans
          (app_mono le_rfl (hz.trans (a.isClosure.extensive _)))
    obtain ⟨v, hv⟩ := hval w le_rfl
    refine ⟨v, le_antisymm ?_ ?_⟩
    · conv_lhs => rw [← Completion.iSup_embed_below X]
      refine iSup_le fun y => (Completion.embed_le_iff _ _).mpr ?_
      obtain ⟨z, hwz, hyz⟩ := Completion.below_directed X w y
      obtain ⟨u, hu⟩ := hval z hwz
      have he := hd v u (by rw [← hv, ← hu]; exact app_mono le_rfl hwz)
      rw [he, ← hu]
      exact hyz.trans (a.isClosure.extensive _)
    · rw [← hv]
      exact (Completion.embed_app_le le_rfl w.property).trans hc.le
  · rintro ⟨v, rfl⟩
    rw [Completion.app_embed, Completion.app_embed]
    exact ⟨congrArg embed (a.total_encode v).1, congrArg embed (a.total_encode v).2⟩

namespace GuardedExport

private theorem k_not_inr (x : Behavior) : ¬ K ≤ inr x := by
  intro h
  have he := app_mono (app_mono h (le_refl TOP)) (le_refl (⊥ : Behavior))
  rw [k_apply, inr_apply, bot_apply] at he
  exact (not_le_of_gt bot_lt_top) he

private theorem inr_not_k (x : Behavior) : ¬ inr x ≤ K := by
  intro h
  have he := app_mono (app_mono h (le_refl (⊥ : Behavior))) (le_refl TOP)
  rw [k_apply, inr_apply, top_apply] at he
  exact (not_le_of_gt bot_lt_top) he

private theorem inr_le {x y : Behavior} (h : inr x ≤ inr y) : x ≤ y := by
  have he := app_mono (app_mono h (le_refl I)) (le_refl I)
  rwa [inr_apply, inr_apply, Plotkin.id_app, Plotkin.id_app] at he

private theorem pair_le {x y u v : Behavior} (h : Algebra.pair x y ≤ Algebra.pair u v) :
    x ≤ u ∧ y ≤ v := by
  exact ⟨by simpa only [pair_k_apply] using app_mono h (le_refl K),
    by simpa only [pair_false_apply] using app_mono h (le_refl falseSelector)⟩

theorem Ty.encode_discrete (a : Ty) (x y : a.Value) (h : a.encode x ≤ a.encode y) : x = y := by
  induction a with
  | unit => exact Subsingleton.elim _ _
  | bool =>
    change (if (x : Bool) then K else falseSelector) ≤ (if (y : Bool) then K else falseSelector) at h
    cases x <;> cases y <;> try rfl
    · have he := app_mono (app_mono h (le_refl (⊥ : Behavior))) (le_refl TOP)
      simp only [Bool.false_eq_true, ite_false, ite_true, falseSelector_apply, k_apply] at he
      exact ((not_le_of_gt bot_lt_top) he).elim
    · have he := app_mono (app_mono h (le_refl TOP)) (le_refl (⊥ : Behavior))
      simp only [Bool.false_eq_true, ite_false, ite_true, falseSelector_apply, k_apply] at he
      exact ((not_le_of_gt bot_lt_top) he).elim
  | nat =>
    change Testable.numeral x ≤ Testable.numeral y at h
    induction x generalizing y with
    | zero => cases y with
      | zero => rfl
      | succ => exact (k_not_inr _ h).elim
    | succ x ih => cases y with
      | zero => exact (inr_not_k _ h).elim
      | succ y => exact congrArg Nat.succ (ih y (inr_le h))
  | prod a b ha hb =>
    obtain ⟨hu, hv⟩ := pair_le h
    exact Prod.ext (ha _ _ hu) (hb _ _ hv)
  | list a ha =>
    change Testable.encodeList a.testable x ≤ Testable.encodeList a.testable y at h
    induction x generalizing y with
    | nil => cases y with
      | nil => rfl
      | cons => exact (k_not_inr _ h).elim
    | cons x xs ih => cases y with
      | nil => exact (inr_not_k _ h).elim
      | cons y ys =>
        obtain ⟨hu, hv⟩ := pair_le (inr_le h)
        exact congrArg₂ List.cons (ha _ _ hu) (ih ys hv)

theorem Ty.completed_total_iff (a : Ty) (X : Completion) :
    Completion.app (embed a.testable.cast) X = X ∧
      Completion.app (embed a.testable.test) X = embed I ↔ ∃ v, X = embed (a.encode v) :=
  a.testable.completed_total_iff a.encode_discrete X

end GuardedExport

end Hstar
