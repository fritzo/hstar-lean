module

import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.CompletedApplication
public import Hstar.PartrecCompiler
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.QLessTrees

/-! # Semantic evaluator tests in the completed observation model -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.QLess.Trees
open Hstar.PartrecCompiler (num)
open Hstar.Plotkin (idB idB_ne_bot finset_sup_app)

local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed idB
local notation "K" => (Algebra.denote Term.k : Behavior)

theorem app_directed_embed {ι : Type} [Nonempty ι] (f : Completion) {x : ι → Behavior}
    (hx : Directed (· ≤ ·) x) :
    app f (⨆ i, embed (x i)) = ⨆ i, app f (embed (x i)) := by
  refine le_antisymm (iSup_le fun b => iSup_le fun y => ?_)
    (iSup_le fun i => app_mono le_rfl (le_iSup (fun j => embed (x j)) i))
  exact (embed_app_le_iSup hx b.val y.property).trans
    (iSup_le fun i => le_iSup_of_le i (embed_app_le b.property le_rfl))

private theorem ne_bot : I ≠ BOT := fun h => idB_ne_bot (embedding.injective h)

/-- Even a promise of two possible evaluation results is enough. -/
theorem no_divergence (o c : Completion) :
    ¬ ∀ e : Behavior, (app (embed e) c = BOT → app (app o (embed e)) c = I) ∧
      (app (embed e) c = I → app (app o (embed e)) c = BOT) := by
  intro h
  have hh := app_mono (app_mono (le_refl o) (embed_bot_le (embed (Behavior.app K idB))))
    (le_refl c)
  rw [(h _).1 (bot_apply c), (h _).2 (by rw [← app_embed, k_apply])] at hh
  exact ne_bot (le_antisymm hh (embed_bot_le _))

private def entry (i : ℕ) := Behavior.app baseRow (num i)

private def prefixRows (n : ℕ) := (Finset.range n).sup entry

private theorem prefix_mono : Monotone prefixRows :=
  fun _ _ h => Finset.sup_mono (Finset.range_mono h)

private theorem prefix_eq (n i : ℕ) :
    Behavior.app (prefixRows n) (num i) = if i < n then idB else ⊥ := by
  rw [prefixRows, finset_sup_app]
  simp only [entry, baseRow_apply, row_num]
  split
  next h =>
    exact le_antisymm (Finset.sup_le fun j _ => by split <;> simp)
      (Finset.le_sup_of_le (Finset.mem_range.mpr h) (by simp))
  next h =>
    refine le_antisymm (Finset.sup_le fun j hj => ?_) _root_.bot_le
    rw [ite_eq_right (show j ≠ i by rintro rfl; exact h (Finset.mem_range.mp hj))]

private theorem limit_eq :
    embed leftSide = ⨆ n, embed (prefixRows n) := by
  apply le_antisymm
  · rw [leftSide, embed_rows_le]
    exact fun i => le_iSup_of_le (i + 1) ((embed_le_iff _ _).mpr
      (Finset.le_sup (f := entry) (Finset.mem_range.mpr (Nat.lt_succ_self i))))
  · refine iSup_le fun n => (embed_le_iff _ _).mpr (Finset.sup_le fun i _ => ?_)
    exact (embed_le_iff _ _).mp ((embed_rows_le baseRow _).mp le_rfl i)

private theorem limit_total (i : ℕ) : app (embed leftSide) (embed (num i)) = I := by
  have he (x : Completion) :
      app (app (app (embed (Algebra.denote .c)) I) (embed (num i))) x =
      app x (embed (num i)) := by rw [tran_apply, identity_apply]
  rw [limit_eq, ← he, app_directed_embed _ prefix_mono.directed_le]
  simp only [he]
  simp only [app_embed, prefix_eq]
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le (i + 1) ?_)
  · split
    · exact le_rfl
    · exact embed_bot_le _
  · simp

/-- No completed test even on pure evaluators with binary numerical rows.
Only the all-positive case and the first missing row matter. -/
theorem no_totality_below_identity (o c : Completion) :
    ¬ ∀ e : Behavior,
      let r := fun i => app (app (embed e) c) (embed (num i))
      (∀ i, r i = I ∨ r i = BOT) →
      ((∀ i, r i = I) → app (app o (embed e)) c = I) ∧
      ((∃ i, r i = BOT) → app (app o (embed e)) c ≤ I → app (app o (embed e)) c = BOT) := by
  intro h
  dsimp only at h
  let f := comp (app (app (embed (Algebra.denote .c)) o) c) (embed K)
  have hf (x : Behavior) : app f (embed x) = app (app o (embed (Behavior.app K x))) c := by
    rw [comp_apply, tran_apply, app_embed]
  have good : app f (embed leftSide) = I := by
    rw [hf]
    apply (h _ ?_).1
    · intro i
      rw [← app_embed, k_apply, limit_total]
    · intro i
      left
      rw [← app_embed, k_apply, limit_total]
  have bad (n : ℕ) : app f (embed (prefixRows n)) = BOT := by
    rw [hf]
    apply (h _ ?_).2
    · refine ⟨n, ?_⟩
      rw [← app_embed, k_apply, app_embed, prefix_eq, ite_eq_right (lt_irrefl _)]
    · rw [← hf, ← good]
      apply app_mono le_rfl
      rw [limit_eq]
      exact le_iSup (fun i => embed (prefixRows i)) n
    · intro i
      rw [← app_embed, k_apply, app_embed, prefix_eq]
      split <;> simp
  rw [limit_eq, app_directed_embed _ prefix_mono.directed_le] at good
  simp only [bad, iSup_const] at good
  exact ne_bot good.symm

theorem no_totality (o c : Completion) :
    ¬ ∀ e : Behavior,
      let r := fun i => app (app (embed e) c) (embed (num i))
      (∀ i, r i = I ∨ r i = BOT) →
      ((∀ i, r i = I) → app (app o (embed e)) c = I) ∧
      ((∃ i, r i = BOT) → app (app o (embed e)) c = BOT) := by
  intro h
  apply no_totality_below_identity o c
  intro e r hr
  exact ⟨(h e hr).1, fun hb _ => (h e hr).2 hb⟩

end Hstar.Observation.Completion
