module

public import Hstar.Oracle.ZeroFiber
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.StrictPairCompleteness
import Hstar.CallbackObservations
public import Hstar.Church.NumeralCast
import Hstar.Church.TreeRepair

/-! # A pure test for the complement of the lower set of Y -/

@[expose] public noncomputable section

namespace Hstar.Observation

open Hstar.ChurchNumeral Hstar.ClosedLambda

namespace Behavior

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "V" => (Algebra.denote Term.closure : Behavior)

private theorem tree_bound (t : Tree) (h : t.value I ⊥ ≤ ⊥) (f x : Behavior) :
    t.value f x ≤ app (closure f) x := by
  induction t with
  | zero => exact le_closure _ _
  | bot => rw [Tree.value_bot]; exact _root_.bot_le
  | top =>
    rw [Tree.value_top] at h
    exact (bot_ne_top (le_antisymm _root_.bot_le h)).elim
  | succ t ih =>
    rw [Tree.value_succ, identity_apply] at h
    exact (app_mono le_rfl (ih h)).trans (map_closure_le _ _)
  | join a b ha hb =>
    rw [Tree.value_join, sup_le_iff] at h
    exact sup_le (ha h.1) (hb h.2)

private theorem cast_bound (u : Behavior) (h : app (app (app raw u) I) ⊥ ≤ ⊥) :
    app raw u ≤ V := by
  apply le_of_context_ne_bot
  intro c hc
  obtain ⟨t, ht, hn⟩ := treeOutputCover u c hc
  have hle : t.term.denote Fin.elim0 ≤ V := by
    apply Algebra.le_of_app_le
    intro f
    apply Algebra.le_of_app_le
    intro x
    have h0 := (app_mono (app_mono ht (le_refl I)) (le_refl (⊥ : Behavior))).trans h
    rw [Tree.term_apply] at h0
    exact (t.term_apply f x).trans_le (tree_bound t h0 f x)
  exact fun hz => hn (le_antisymm ((c.act_mono hle).trans_eq hz) _root_.bot_le)

def ignoreBase : Behavior := lam3 (v2 ⋆ v1)

theorem ignoreBase_apply (u f x : Behavior) :
    app (app (app ignoreBase u) f) x = app u f := by unfold ignoreBase; beta

def yCheck : Behavior := lam1 (cst raw ⋆ (cst ignoreBase ⋆ v0) ⋆ cst I ⋆ cst ⊥)

theorem yCheck_apply (u : Behavior) :
    app yCheck u = app (app (app raw (app ignoreBase u)) I) ⊥ := by unfold yCheck; beta

theorem yCheck_Y : app yCheck Y ≤ ⊥ := by
  rw [yCheck_apply]
  apply (raw_head_le_iff _ _ [I, ⊥]).mpr
  intro r s h
  simp only [applyList, transport_apply, ignoreBase_apply, Algebra.identity_comp,
    leastFixedPoint_apply, ← fixed_comp]
  apply fixed_le
  rw [comp_apply]
  exact (Algebra.admissible_iff _ _).mp h _

theorem yCheck_iff (u : Behavior) : app yCheck u ≤ ⊥ ↔ u ≤ Y := by
  refine ⟨fun h => ?_, fun hu => (app_mono le_rfl hu).trans yCheck_Y⟩
  rw [yCheck_apply] at h
  have hh := (Hereditary.raw_extensive typeCode _).trans (cast_bound _ h)
  apply Algebra.le_of_app_le
  intro f
  have hs := app_mono (app_mono hh (le_refl f)) (le_refl (⊥ : Behavior))
  rw [ignoreBase_apply] at hs
  change app u f ≤ app Y f
  rw [leastFixedPoint_apply]
  exact hs.trans (closure_le f _root_.bot_le (fixed_unfold _).ge)

def yReject : Behavior := Algebra.comp div yCheck

theorem yReject_apply (u : Behavior) :
    app yReject u = app div (app yCheck u) := comp_apply _ _ _

end Behavior

namespace Completion

local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)

theorem box_eval (c x : Completion) :
    app (app (embed (Algebra.denote .box)) c) x = app x c := by
  approximate_completion
  exact Behavior.box_apply _ _

theorem yReject_eq_zeroFiber :
    embed Behavior.yReject = zeroFiber Set.univ (embed (Behavior.box Y)) := by
  apply le_antisymm
  · apply le_sSup
    refine ⟨Set.mem_univ _, ?_⟩
    rw [app_embed, Behavior.box_apply, Behavior.yReject_apply,
      le_bot_iff.mp Behavior.yCheck_Y, Behavior.div_bot]
  · apply sSup_le
    intro x hx
    have h := hx.2
    unfold Behavior.box at h
    rw [← app_embed, box_eval] at h
    refine (iSup_embed_below x).ge.trans (iSup_le fun b => (embed_le_iff _ _).mpr ?_)
    apply Algebra.le_of_app_le
    intro u
    change ap b.val u ≤ ap Behavior.yReject u
    rw [Behavior.yReject_apply]
    by_cases hu : u ≤ Y
    · exact (Behavior.app_mono le_rfl hu).trans
        (((embed_le_iff _ _).mp ((embed_app_le b.property le_rfl).trans_eq h)).trans _root_.bot_le)
    · rw [Behavior.div_eq_top_of_ne_bot (fun he => hu ((Behavior.yCheck_iff _).mp he.le))]
      exact _root_.le_top

/-- Iterating the residual of evaluation cannot give an intermediate value. -/
theorem evaluation_dichotomy (c : Completion) :
    let w := inductiveSup Set.univ (app (embed (Algebra.denote .box)) c)
    w = embed (Top.top : Behavior) ∨ w = BOT := by
  intro w
  have hk : app (embed (Algebra.denote .k)) w ≤ w := by
    apply inductiveSup_closed _ _ _ (Set.mem_univ _)
    rw [box_eval, k_apply]
  have h : w ≤ app w BOT := by
    exact (k_apply w BOT).ge.trans (app_mono hk le_rfl)
  exact (double_bot (h.trans (app_mono h le_rfl))).imp_right
    fun hb => le_antisymm hb (embed_bot_le _)

theorem eval_Y_inductive :
    inductiveSup Set.univ (embed (Behavior.box Y)) = embed (Top.top : Behavior) := by
  unfold Behavior.box
  rw [← app_embed]
  refine (evaluation_dichotomy (embed Y)).resolve_right ?_
  intro h
  have hi : embed (Algebra.denote .identity) ≠ BOT := fun he =>
    Hstar.Plotkin.idB_ne_bot (embedding.injective he)
  have hb : embed (Behavior.box (Algebra.denote .identity)) ≤ BOT := by
    refine le_trans ?_ h.le
    apply inductiveSup_closed _ _ _ (Set.mem_univ _)
    rw [box_eval, app_embed, Behavior.box_apply, Behavior.leastFixedPoint_apply,
      TypeConstruction.raw_fixedPoint_identity]
    exact embed_bot_le _
  have hh := (embed_le_iff _ _).mp hb
  have hg := Behavior.app_mono hh (le_refl (Algebra.denote .identity : Behavior))
  rw [Behavior.box_identity, Behavior.bot_apply] at hg
  exact hi (congrArg embed (le_antisymm hg _root_.bot_le))

end Completion
end Hstar.Observation
