module

public import Hstar.Oracle.WellFounded
public import Hstar.Oracle.ClosureOrdinal
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Coupled

/-! # The ranks of states under residual iteration -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Reach

open Hstar.QLess.Trees (ComputesChild)
open Hstar.PartrecCompiler (num)
open Hstar.EffectiveHierarchy OrdinalApprox
open Behavior (box box_apply)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

def next (e : Behavior) : Completion →o Completion where
  toFun := ruleStep Set.univ (embed (bind (transition e)))
  monotone' := (bind_additive _).adjunction.monotone_u

def stage (e : Behavior) (o : Ordinal.{0}) := lfpApprox (next e) BOT o

variable {e : Behavior} {r : ℕ → ℕ → Prop}

theorem stage_sound (e : Behavior) (o : Ordinal.{0}) :
    stage e o ≤ wellFoundedPart (transition e) := by
  apply lfpApprox_le_of_mem_fixedPoints _ _ (embed_bot_le _)
  have hh := covariantSup_eq (embed (bind (transition e))) (embed (Algebra.denote .identity))
  rw [covariantSup_identity, identity_apply] at hh
  exact hh.symm

theorem enter (he : ComputesChild e r) {n : ℕ} (h : Acc r n) {o : Ordinal.{0}} (ho : h.rank < o) :
    embed (box (num n)) ≤ stage e o := by
  induction h generalizing o with
  | intro n h ih =>
    refine le_trans ?_ (apply_lfpApprox_le_lfpApprox_of_lt (next e) ho)
    apply ruleStep_le.mp le_rfl _ (Set.mem_univ _)
    rw [app_embed, bind_box, transition_le he]
    exact fun i hi => ih i hi ((Acc.intro n h).rank_lt_of_rel hi)

private theorem silent {x : Completion} (he : ComputesChild e r) (hx : ¬ TOP ≤ x) (n : ℕ)
    (hn : ¬ ∀ i, r i n → embed (box (num i)) ≤ x) :
    app (next e x) (embed (ap lookup (num n))) ≤ BOT := by
  change app (ruleStep _ _ _) _ ≤ _
  rw [bind_residual _ hx, enumeration_apply]
  refine iSup_le fun b => iSup_le fun hb => ?_
  rw [lookup_apply]
  rw [transition_apply] at hb
  rcases cases_code b with hp | ⟨m, hv, hm⟩ | ht
  · rw [hp, Behavior.bot_apply]
  · have hne : n ≠ m := by
      rintro rfl
      apply hn
      rw [← transition_le he, transition_apply, valid_num, code_num, ← hv, ← hm]
      exact hb
    rw [hv, hm, Plotkin.id_app, PartrecCompiler.eq_num, ite_eq_right hne]
  · rw [ht, Behavior.top_apply] at hb
    exact (hx hb).elim

theorem stage_iff (he : ComputesChild e r) (o : Ordinal.{0}) (n : ℕ) :
    embed (box (num n)) ≤ stage e o ↔ ∃ h : Acc r n, h.rank < o := by
  refine ⟨?_, fun ⟨h, ho⟩ => enter he h ho⟩
  induction o using WellFoundedLT.induction generalizing n with
  | ind o ih =>
    intro hn
    by_contra h
    have hs : app (stage e o) (embed (ap lookup (num n))) ≤ BOT := by
      rw [stage, lfpApprox, sup_app, bot_apply, iSup_app_embed]
      refine sup_le le_rfl (iSup_le fun j => ?_)
      rw [iSup_app_embed]
      refine iSup_le fun hj => silent he (x := stage e j) ?_ n ?_
      · have hw := stage_sound e j
        rw [wellFoundedPart_transition he] at hw
        exact fun ht => states_proper r (ht.trans hw)
      · intro hall
        have hh (i : ℕ) (hi : r i n) := ih j hj i (hall i hi)
        have ha : Acc r n := .intro n fun i hi => (hh i hi).choose
        apply h
        refine ⟨ha, lt_of_le_of_lt ?_ hj⟩
        rw [Acc.rank_eq]
        exact Ordinal.iSup_le fun i => Order.succ_le_of_lt (hh i.val i.property).choose_spec
    have ht := (app_mono hn le_rfl).trans hs
    rw [app_embed, box_apply, lookup_num, ite_eq_left rfl, embed_le_iff] at ht
    exact Plotkin.idB_ne_bot (le_antisymm ht _root_.bot_le)

theorem full (he : ComputesChild e r) (hr : PrimrecRel r) :
    stage e QLess.cutoff = wellFoundedPart (transition e) := by
  apply le_antisymm (stage_sound _ _)
  rw [wellFoundedPart_transition he]
  refine sup_le (enumeration_le.mpr fun x hx => ?_) (iSup_le fun n => iSup_le fun hn => ?_)
  · have hp : 0 < QLess.cutoff := by
      obtain ⟨o, ho, h⟩ := exists_presented_gt_rank
        (show PrimrecRel (fun _ _ : ℕ => (0 : ℕ) = 1) from
          Primrec.eq.comp (Primrec.const 0) (Primrec.const 1)) (Acc.intro 0 (by simp))
      exact lt_of_le_of_lt (_root_.bot_le) (h.trans_le (QLess.cutoff_spec.1 ho))
    refine le_trans ?_ (apply_lfpApprox_le_lfpApprox_of_lt (next e) hp)
    apply ruleStep_le.mp le_rfl _ (Set.mem_univ _)
    rw [app_embed, bind_box, transition_apply, hx, Behavior.bot_apply]
    exact embed_bot_le _
  · obtain ⟨o, ho, h⟩ := exists_presented_gt_rank hr hn
    exact enter he hn (h.trans_le (QLess.cutoff_spec.1 ho))

end Hstar.Observation.Completion.Reach
