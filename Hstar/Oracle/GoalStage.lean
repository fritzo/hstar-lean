module

public import Hstar.Oracle.GoalCode
public import Hstar.Oracle.ResidualStage
import Hstar.Oracle.Sharp
import Hstar.Oracle.Coupled
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Compiling arbitrary recursive predecessor graphs into subgoal programs -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.QLess Hstar.EffectiveHierarchy
open Hstar.PartrecCompiler (num numTerm denote_numTerm encodeTerm)
open Hstar.PlotkinFlat (quote)
open Hstar.Quoting (QAPP QAPP_quote fixTerm denote_fixTerm)
open Trees (ComputesChild quoteNumeral quoteNumeral_num)
open Behavior (box)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)

/-- The graph compiler only needs a constructor for an emitted obligation. -/
structure GraphOutput where
  pack : Behavior

namespace GraphOutput

variable (d : GraphOutput)

def code (t : Term) := ap d.pack (quote t)

def children (e : Behavior) := lam3 ((cst e ⋆ v1 ⋆ v0) ⋆
  (cst (Algebra.denote .box) ⋆ (cst d.pack ⋆
    (cst QAPP ⋆ v2 ⋆ (cst quoteNumeral ⋆ v0)))) ⋆ cst ⊥)

def family (e : Behavior) := lam2 (cst Trees.rows ⋆ (cst (d.children e) ⋆ v1 ⋆ v0))

def goal (e : Behavior) (n : ℕ) := Term.app (fixTerm (d.family e)) (numTerm n)

variable {e : Behavior} {r : ℕ → ℕ → Prop}

theorem goal_le (he : ComputesChild e r) (n : ℕ) (x : Completion) :
    embed (Algebra.denote (d.goal e n)) ≤ x ↔
      ∀ i, r i n → embed (box (d.code (d.goal e i))) ≤ x := by
  classical
  have hf (a b : Behavior) : ap (ap (d.family e) a) b =
      ap Trees.rows (ap (ap (d.children e) a) b) := by unfold family; beta
  change embed (ap (Algebra.denote (fixTerm _)) (Algebra.denote (numTerm n))) ≤ x ↔ _
  rw [denote_fixTerm, denote_numTerm, hf, Trees.embed_rows_le]
  apply forall_congr'
  intro i
  have hc (a : Behavior) : ap (ap (ap (d.children e) a) (num n)) (num i) =
      ap (ap (ap (ap e (num n)) (num i)) (box (ap d.pack
        (ap (ap QAPP a) (ap quoteNumeral (num i)))))) ⊥ := by
    unfold children box
    beta
  rw [hc, he, quoteNumeral_num, QAPP_quote]
  split
  next h => rw [Behavior.k_apply]; simp only [h, true_implies]; rfl
  next h => rw [Behavior.falseSelector_apply]; simp [h, embed_bot_le]

end GraphOutput

namespace GoalCode

variable (d : GoalCode) {e : Behavior} {r : ℕ → ℕ → Prop}

abbrev family := (GraphOutput.mk d.pack).family
abbrev goal := (GraphOutput.mk d.pack).goal

theorem goal_le (he : ComputesChild e r) (n : ℕ) (x : Completion) :
    embed (Algebra.denote (d.goal e n)) ≤ x ↔
      ∀ i, r i n → embed (box (d.code (d.goal e i))) ≤ x :=
  (GraphOutput.mk d.pack).goal_le he n x

def stage := ResidualStage.stage (embed (bind d.transition))

theorem rank_lt (he : ComputesChild e r) (o : Ordinal.{0}) (n : ℕ)
    (hn : embed (box (d.code (d.goal e n))) ≤ d.stage o) : ∃ h : Acc r n, h.rank < o := by
  induction o using WellFoundedLT.induction generalizing n with
  | ind o ih =>
    by_contra h
    let t := d.goal e n
    let p := d.probe (encodeTerm t)
    have hs : app (d.stage o) (embed p) ≤ BOT := by
      rw [stage, ResidualStage.stage, ResidualStage.rounds, OrdinalApprox.lfpApprox, sup_app, bot_apply, iSup_app_embed]
      refine sup_le le_rfl (iSup_le fun j => ?_)
      rw [iSup_app_embed]
      refine iSup_le fun hj => ?_
      have hp : ¬ embed (Top.top : Behavior) ≤ d.stage j :=
        fun ht => d.proper (ht.trans (ResidualStage.sound _ _))
      change app (ruleStep Set.univ (embed (bind d.transition)) (app (embed (Algebra.denote .identity)) (d.stage j))) _ ≤ _
      rw [identity_apply]
      rw [bind_residual _ hp, enumeration_apply]
      refine iSup_le fun b => iSup_le fun hb => ?_
      rcases d.probe_bound hp hb t with hz | ⟨_, ht⟩
      · exact (congrArg embed hz).le
      have hall := (d.goal_le he n _).mp ht
      have hh (i) (hi : r i n) := ih j hj i (hall i hi)
      have ha : Acc r n := .intro n fun i hi => (hh i hi).choose
      apply False.elim
      apply h
      refine ⟨ha, lt_of_le_of_lt ?_ hj⟩
      rw [Acc.rank_eq]
      exact Ordinal.iSup_le fun i => Order.succ_le_of_lt (hh i.val i.property).choose_spec
    have ht := (app_mono hn le_rfl).trans hs
    unfold p t at ht
    rw [app_embed, Behavior.box_apply, probe_code, embed_le_iff] at ht
    exact Plotkin.idB_ne_bot (le_antisymm ht _root_.bot_le)

theorem full : d.stage cutoff = d.W := ResidualStage.full _

theorem accessible (he : ComputesChild e r) (n : ℕ) :
    embed (box (d.code (d.goal e n))) ≤ d.W ↔ Acc r n := by
  constructor
  · rw [← full]
    exact fun h => (d.rank_lt he _ _ h).choose
  · intro h
    induction h with
    | intro n _ ih => exact (d.program _).mpr ((d.goal_le he n _).mpr ih)

theorem sharp (o : Ordinal.{0}) : d.stage o = d.W ↔ cutoff ≤ o := by
  constructor
  · intro h
    obtain ⟨edge, f, hedge, hf, ha⟩ := tableIndex_coanalytic.has_computable_accessibility
    let g (i n : ℕ) := edge (Nat.pair n i) = true
    have hg : PrimrecRel g :=
      Primrec.eq.comp (hedge.comp (Primrec₂.natPair.comp Primrec.snd Primrec.fst)) (Primrec.const true)
    obtain ⟨a, hh⟩ := Trees.exists_computesChild hedge.to_comp
    refine Reach.rank_cutoff hg hf ha fun n hn => ?_
    have hm := (d.accessible hh (f n)).mpr hn
    rw [← h] at hm
    exact (d.rank_lt hh _ _ hm).choose_spec
  · intro h
    apply le_antisymm (ResidualStage.sound _ _)
    change d.W ≤ d.stage o
    rw [← full]
    exact OrdinalApprox.lfpApprox_mono_right _ h

end GoalCode
end Hstar.Observation.Completion
