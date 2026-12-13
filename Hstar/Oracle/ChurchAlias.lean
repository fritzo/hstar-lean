module

public import Hstar.Oracle.ChurchGoal
import Hstar.Oracle.CompletedLimits

/-! # Why a numerical tag alone cannot validate a Church program -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.GoalCode.Church

open Hstar.ClosedLambda Hstar.PartrecCompiler
open Hstar.Plotkin (idB idB_ne_bot)
open Hstar.PlotkinFlat (decP_num)

local notation "ap" => Behavior.app
local notation "K" => (Algebra.denote Term.k : Behavior)

def forged := lam4 (v2 ⋆ cst ⊥ ⋆ (cst K ⋆ cst (num 1)))

private theorem forged_apply (a b c d : Behavior) :
    ap (ap (ap (ap forged a) b) c) d = ap (ap b ⊥) (ap K (num 1)) := by
  unfold forged
  beta

theorem false_leaf :
    ap index forged = num (encodeTerm .k) ∧ ap eval forged = ⊥ ∧
      kit.code .k ≤ ap kit.cast forged ∧
      ¬ embed (Behavior.box (kit.code .k)) ≤ kit.W := by
  have hi : ap index forged = num (encodeTerm .k) := by
    have h (x : Behavior) : ap index x = ap (ap (ap (ap x (num 0)) (num 1)) (num 2)) combine := by
      unfold index
      beta
    rw [h, forged_apply, num_succ_apply, Behavior.k_apply]
    rfl
  have he : ap eval forged = ⊥ := by
    have h (x : Behavior) : ap eval x =
        ap (ap (ap (ap x (Algebra.denote .s)) K) (Algebra.denote .j)) idB := by
      unfold eval
      beta
    rw [h, forged_apply, Behavior.k_apply]
  refine ⟨hi, he, ?_, ?_⟩
  · have hh := Behavior.map_closure_le kit.repair forged
    have hl := (Behavior.app_mono (le_refl kit.repair) (Behavior.le_closure kit.repair forged)).trans hh
    rw [repair_apply, show ap kit.index forged = _ from hi, Reach.valid_num, Reach.code_num,
        decP_num, Plotkin.id_app] at hl
    exact hl
  · rw [program]
    intro hk
    have hh := app_mono hk (le_refl (embed (ap K idB)))
    rw [W, wellFoundedPart_eq, enumeration_apply] at hh
    have hle : embed (ap K (ap K idB)) ≤ embed idB := by
      rw [← app_embed]
      refine hh.trans (iSup_le fun x => iSup_le fun _ => ?_)
      rw [Behavior.k_apply]
    rw [embed_le_iff] at hle
    have hb := Behavior.app_mono hle (le_refl (⊥ : Behavior))
    rw [Behavior.k_apply, Plotkin.id_app] at hb
    have ht := Behavior.app_mono hb (le_refl (⊥ : Behavior))
    rw [Behavior.k_apply, Behavior.bot_apply] at ht
    exact idB_ne_bot (le_antisymm ht _root_.bot_le)

theorem forged_rejected : ¬ embed (Behavior.box forged) ≤ kit.W := by
  obtain ⟨_, _, hl, hn⟩ := false_leaf
  rw [kit.reflect]
  intro h
  have hc : ap kit.transition (kit.code .k) ≤ ap kit.transition forged := by
    have ht : ap kit.tag (kit.code .k) ≤ ap kit.tag forged := by
      rw [tag, Behavior.comp_apply, Behavior.comp_apply, cast_code]
      exact Behavior.app_mono le_rfl hl
    rw [transition_apply, transition_apply, cast_code]
    exact Behavior.app_mono (Behavior.app_mono le_rfl (Behavior.app_mono le_rfl ht))
      (Behavior.app_mono le_rfl (Behavior.app_mono le_rfl hl))
  exact hn ((kit.reflect _).mpr (((embed_le_iff _ _).mpr hc).trans h))

def extra := lam4 (cst (num 1))

private theorem extra_apply (a b c d : Behavior) :
    ap (ap (ap (ap extra a) b) c) d = num 1 := by
  unfold extra
  beta

theorem larger_fixed :
    ∃ x, kit.code .k < x ∧ ap kit.cast x = x ∧ ap kit.tag x = num (encodeTerm .k) := by
  let x := kit.code .k ⊔ extra
  have hi : ap kit.index x = num (encodeTerm .k) := by
    have h (y : Behavior) : ap kit.index y =
        ap (ap (ap (ap y (num 0)) (num 1)) (num 2)) combine := by
      change ap index y = _
      unfold index
      beta
    simp only [h, x, Behavior.sup_app, extra_apply]
    rw [← h, code, kit.number]
    exact sup_idem _
  have hc : ap kit.cast x = x := by
    rw [cast, Behavior.closure_eq_iff, repair_apply, hi, Reach.valid_num, Reach.code_num,
      decP_num, Plotkin.id_app]
    exact le_sup_left
  refine ⟨x, lt_of_le_not_ge le_sup_left ?_, hc, by rw [tag, Behavior.comp_apply, hc, hi]⟩
  intro hn
  have hl : extra ≤ kit.code .k := le_sup_right.trans hn
  have hb := Behavior.app_mono (Behavior.app_mono (Behavior.app_mono
    (Behavior.app_mono hl (le_refl (⊥ : Behavior))) (le_refl ⊥)) (le_refl ⊥)) (le_refl ⊥)
  have hk : ap (ap (ap (ap (kit.code .k) ⊥) ⊥) ⊥) ⊥ = ⊥ := by
    rw [code_eq, tree]
    unfold leafK
    beta
  rw [extra_apply, hk] at hb
  have ht := Behavior.app_mono (Behavior.app_mono hb (le_refl ⊥)) (le_refl (ap K idB))
  rw [num_succ_apply, Behavior.k_apply, Behavior.bot_apply, Behavior.bot_apply] at ht
  exact idB_ne_bot (le_antisymm ht _root_.bot_le)

end Hstar.Observation.Completion.GoalCode.Church
