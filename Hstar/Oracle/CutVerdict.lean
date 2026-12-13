module

public import Hstar.Oracle.Residual
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Coupled

/-! # Exact answers for the original opposing cuts -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Cuts

open Hstar.PartrecCompiler (num)
open Hstar.Plotkin (idB)
open Hstar.QLess (rawSemi_bot)
open Hstar.TestingLogic (isSemi_rawSemi isClosure_rawSemi)
open Behavior (rawSemi)

local notation "ap" => Behavior.app
local notation "I" => embed idB
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

theorem additive_premises (e : Behavior) : Additive (embed (premises e)) := by
  apply additive_embed
  · refine le_antisymm ((embed_le_iff _ _).mp ((premises_le e ⊥ BOT).mpr fun i => ?_))
      _root_.bot_le
    rw [Behavior.bot_apply, rawSemi_bot, Behavior.bot_apply]
  · intro x y
    refine le_antisymm ?_ (sup_le (Behavior.app_mono le_rfl le_sup_left)
      (Behavior.app_mono le_rfl le_sup_right))
    apply (embed_le_iff _ _).mp
    rw [embed_sup, premises_le]
    intro n
    have hj : Behavior.PreservesJoin rawSemi := by
      rw [Behavior.rawSemi_eq_semiCandidate]
      exact Behavior.semiCandidate_preservesJoin
    rw [Behavior.sup_app, hj, Behavior.sup_app, embed_sup]
    exact sup_le_sup ((premises_le e x _).mp le_rfl n) ((premises_le e y _).mp le_rfl n)

private def bounded : Completion :=
  ⨆ b : Behavior, ⨆ (_ : ∀ n, ap b (ap probe (num n)) ≤ idB), embed b

private theorem bounded_probe (n : ℕ) : app bounded (embed (ap probe (num n))) ≤ I := by
  rw [bounded, iSup_app_embed]
  refine iSup_le fun b => ?_
  rw [iSup_app_embed]
  exact iSup_le fun hb => by rw [app_embed, embed_le_iff]; exact hb n

private theorem proper : ¬ TOP ≤ bounded := by
  intro ht
  have hh := (app_mono ht le_rfl).trans (bounded_probe 0)
  rw [top_apply] at hh
  have h := app_mono hh (le_refl BOT)
  rw [top_apply, identity_apply, embed_le_iff] at h
  exact Behavior.bot_ne_top (le_antisymm _root_.bot_le h)

private theorem bounded_closed (e : Behavior) (s : Set Completion) :
    InductiveBound s (embed (premises e)) bounded := by
  intro y _ hy
  refine (iSup_embed_below y).ge.trans (iSup_le fun b => le_iSup_of_le b.val ?_)
  suffices good : ∀ i, ap b.val (ap probe (num i)) ≤ idB from le_iSup_of_le good le_rfl
  intro i
  have h := (premises_le e b.val _).mp ((embed_app_le le_rfl b.property).trans hy) i
  apply (isClosure_rawSemi.extensive _).trans
  rcases isSemi_rawSemi (ap b.val (ap probe (num i))) with hb | hi | ht
  · rw [hb]; exact _root_.bot_le
  · exact hi.le
  · rw [ht, Behavior.top_apply] at h
    exact (proper h).elim

open Classical in
theorem inductive_exact {e : Behavior} {r : ℕ → ℕ → Prop}
    (he : Hstar.QLess.Trees.ComputesChild e r) {s : Set Completion} (hs : allPairs ⊆ s)
    (n : ℕ) :
    app (inductiveSup s (embed (premises e))) (embed (ap probe (num n))) =
      if Acc r n then I else BOT := by
  split
  next hn =>
    have hl : inductiveSup s (embed (premises e)) ≤ bounded := sInf_le (bounded_closed e s)
    refine le_antisymm ((app_mono hl le_rfl).trans (bounded_probe n)) ?_
    have hh := embed_app_le (token_le he hs n hn) (le_refl (embed (ap probe (num n))))
    rwa [token_probe, ite_eq_left rfl] at hh
  next hn => exact of_not_not fun h => hn ((inductive_probe he hs n).mp h)

end Hstar.Observation.Completion.Cuts
