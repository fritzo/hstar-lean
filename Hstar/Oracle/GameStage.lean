module

import Hstar.Oracle.Sharp
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.FixedPointTest
public import Hstar.Oracle.Game
public import Hstar.Oracle.ResidualStage
import Hstar.Oracle.GameStrength

/-! # The closure ordinal of alternating subgoal evaluation -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.QLess Hstar.PartrecCompiler Hstar.EffectiveHierarchy
open Profile ResidualStage

theorem ResidualStage.full_callback (f c : Behavior) :
    rounds (embed f) (embed (Behavior.box c)) cutoff =
      covariantSup (embed f) (embed (Behavior.box c)) := by
  let i := encodeTerm (termOf c)
  apply full_of_front (List.cons i) _ _ (Primrec.list_cons.comp (Primrec.const _) Primrec.id)
  intro x a
  unfold Behavior.box
  rw [← app_embed, box_eval, app_left, mem_iSup]
  have he (b : Behavior) : stack (i :: a) ∈ b.traces ↔ stack a ∈ (Behavior.app b c).traces := by
    simp only [stack, i, List.map_cons, decode_encodeSyntax, ← Behavior.mem_traces_app,
      ← Behavior.denote_eq, denote_termOf]
  constructor
  · rintro ⟨b, hb⟩
    exact b.property ((he _).mpr hb)
  · intro h
    obtain ⟨b, hb, hh⟩ := x.covered h
    exact ⟨⟨b, hh⟩, (he _).mp hb⟩

namespace GoalCode

open Behavior (box)
local notation "ap" => Behavior.app

variable (d : GoalCode)

def gameStage := rounds (embed (bind d.transition)) (embed d.choice)

theorem game_full : d.gameStage cutoff = d.game := full_callback _ _

variable {e : Behavior} {r : ℕ → ℕ → Prop}

private def early (e : Behavior) (r : ℕ → ℕ → Prop) (o : Ordinal.{0}) (x : Behavior) :=
  ∀ n, ap (d.probe (encodeTerm (d.diagonal.goal e n))) x ≠ ⊥ → ∃ h : Acc r n, h.rank < o

private theorem early_bound (he : Trees.ComputesChild e r) (o : Ordinal.{0}) :
    d.gameStage o ≤ enumeration (d.early e r o) := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rw [gameStage, rounds, OrdinalApprox.lfpApprox]
    refine sup_le (embed_bot_le _) (iSup_le fun j => iSup_le fun hj => ?_)
    have hz : ¬ embed (Top.top : Behavior) ≤ app (embed d.choice) (d.gameStage j) :=
      fun h => d.choice_proper _ (h.trans (app_mono le_rfl (ih j hj)))
    change ruleStep Set.univ _ (app (embed d.choice) (d.gameStage j)) ≤ _
    rw [bind_residual _ hz]
    apply enumeration_le.mpr
    intro x hx
    refine le_iSup_of_le x (le_iSup_of_le ?_ le_rfl)
    intro n hn
    have ht := ((d.probe_bound hz hx (d.diagonal.goal e n)).resolve_left hn).2
    have hh (m) (hm : r m n) : ∃ h : Acc r m, h.rank < j := by
      have hl := (d.diagonal.goal_le he n _).mp (ht.trans (app_mono le_rfl (ih j hj))) m hm
      rw [diagonal_code] at hl
      obtain ⟨y, hy, hp⟩ := or_self_iff.mp (d.fork_elim _ _ _ hl)
      exact hy m hp
    have ha : Acc r n := .intro n fun i hi => (hh i hi).choose
    refine ⟨ha, lt_of_le_of_lt ?_ hj⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun i => Order.succ_le_of_lt (hh i.val i.property).choose_spec

theorem game_sharp (o : Ordinal.{0}) : d.gameStage o = d.game ↔ cutoff ≤ o := by
  constructor
  · intro h
    obtain ⟨edge, f, hedge, hf, ha⟩ := tableIndex_coanalytic.has_computable_accessibility
    let g (i n : ℕ) := edge (Nat.pair n i) = true
    have hg : PrimrecRel g :=
      Primrec.eq.comp (hedge.comp (Primrec₂.natPair.comp Primrec.snd Primrec.fst)) (Primrec.const true)
    obtain ⟨a, hh⟩ := Trees.exists_computesChild hedge.to_comp
    refine Reach.rank_cutoff hg hf ha fun n hn => ?_
    have hb := d.early_bound hh o
    rw [h] at hb
    let t := d.diagonal.goal a (f n)
    have hw := (d.game_accessible hh (f n)).mpr hn
    have hp := app_mono hb (le_refl (embed (d.probe (encodeTerm t))))
    rw [game_readout, ite_eq_left hw, enumeration_apply] at hp
    by_contra hlt
    have hs := hp.trans (show _ ≤ embed (⊥ : Behavior) from iSup_le fun x => iSup_le fun hx => by
      have hz : ap (d.probe (encodeTerm t)) x = ⊥ := by
        by_contra he
        exact hlt (hx (f n) he).choose_spec
      exact (congrArg embed hz).le)
    exact Plotkin.idB_ne_bot (le_antisymm ((embed_le_iff _ _).mp hs) _root_.bot_le)
  · intro h
    apply le_antisymm (rounds_sound _ _ _)
    exact d.game_full.ge.trans (OrdinalApprox.lfpApprox_mono_right _ h)

end GoalCode
end Hstar.Observation.Completion
