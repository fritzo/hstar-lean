module

public import Hstar.Oracle.Game
public import Hstar.Oracle.AllNum
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
import Hstar.Oracle.GoalLaws

/-! # Reading an alternating game by a unary test and numerical reflection -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.GoalCode

open Hstar.ClosedLambda Hstar.QLess Hstar.PartrecCompiler
open Hstar.TestingLogic.Testable (natType)
open Hstar.Plotkin (idB idB_ne_bot)
open Behavior (box rawSemi)
local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed idB
local notation "K" => (Algebra.denote Term.k : Behavior)

variable (d : GoalCode)

def matchCode := lam2 (cst Reach.lookup ⋆ (cst d.tag ⋆ v1) ⋆ (cst d.tag ⋆ v0))

def inspect := app (app (embed (Algebra.denote .s)) (comp AllNum.test (embed d.tag)))
  (comp d.game (embed d.matchCode))

def ask := comp (embed rawSemi) d.inspect

theorem ask_apply (x : Behavior) :
    app d.ask (embed x) = app (embed rawSemi) (app (embed (Reach.valid (ap d.tag x)))
      (app d.game (embed (ap d.matchCode x)))) := by
  rw [ask, comp_apply, inspect, subs_apply, comp_apply, app_embed, AllNum.test,
    comp_apply, app_embed, app_embed, comp_apply, app_embed]
  rfl

theorem ask_clash {t u : Term} (h : t ≠ u) :
    app d.ask (embed (d.code t) ⊔ embed (d.code u)) = embed (Top.top : Behavior) := by
  rw [← embed_sup, ask_apply, tag_clash _ h, top_apply, app_embed, rawSemi_top]

theorem ask_semi (x : Completion) : app (embed rawSemi) (app d.ask x) = app d.ask x := by
  rw [ask, comp_apply]
  generalize app d.inspect x = y
  approximate_completion
  exact TestingLogic.isClosure_rawSemi.idempotent _

open Classical in
theorem ask_code (t : Term) : app d.ask (embed (d.code t)) =
    if embed (box (d.code t)) ≤ d.game then I else BOT := by
  have he : ap d.matchCode (d.code t) = d.probe (encodeTerm t) := by
    apply Behavior.ext
    intro x
    rw [probe, Behavior.comp_apply, ← d.tag_code t]
    unfold matchCode
    beta
  rw [ask_apply, tag_code, Reach.valid_num, identity_apply, he, game_readout]
  split
  · rw [app_embed, rawSemi_idB]
  · rw [app_embed, rawSemi_bot]

def branchTest := lam2 (cst (Algebra.denote .j) ⋆ (v1 ⋆ (v0 ⋆ cst K)) ⋆
  (v1 ⋆ (v0 ⋆ cst Behavior.falseSelector)))

def clause := app (embed branchTest) d.ask

theorem clause_pair (t u : Term) :
    app d.clause (embed (Algebra.pair (d.code t) (d.code u))) =
      app d.ask (embed (d.code t)) ⊔ app d.ask (embed (d.code u)) := by
  have h (x : Completion) (p : Behavior) : app (app (embed branchTest) x) (embed p) =
      app x (embed (ap p K)) ⊔ app x (embed (ap p Behavior.falseSelector)) := by
    approximate_completion
    unfold branchTest
    simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
    exact Behavior.j_apply _ _
  rw [clause, h, Behavior.pair_k_apply, Behavior.pair_false_apply]

theorem clause_iff (t u : Term) :
    app d.clause (embed (Algebra.pair (d.code t) (d.code u))) = I ↔
      d.fork t u ≤ app (embed d.choice) d.game := by
  classical
  have hn : BOT ≠ I := fun h => idB_ne_bot (embedding.injective h.symm)
  rw [clause_pair, ask_code, ask_code, fork_iff]
  split_ifs <;> simp_all [sup_eq_left.mpr (embed_bot_le I), sup_eq_right.mpr (embed_bot_le I)]

def obligations (f : Behavior) := ap Trees.rows (Algebra.comp (Algebra.denote .box) f)

theorem forall_iff (t : Term) (f : Behavior) (he : Algebra.denote t = obligations f) :
    app d.ask (embed (d.code t)) = I ↔
      ∀ n, embed (box (ap f (num n))) ≤ app (embed d.choice) d.game := by
  classical
  have hn : BOT ≠ I := fun h => idB_ne_bot (embedding.injective h.symm)
  rw [ask_code, game_eval, he, obligations, Trees.embed_rows_le]
  simp only [Behavior.comp_apply]
  split <;> simp_all [box]

/-- A row supplies two alternatives. The program may include its own code. -/
theorem game_all_num (t : Term) (f : Behavior) (he : Algebra.denote t = obligations f)
    (hf : ∀ n, ∃ a b, ap f (num n) = Algebra.pair (d.code a) (d.code b)) :
    app d.ask (embed (d.code t)) = I ↔
      AllNum.test = app (app (embed (Algebra.denote .s)) AllNum.test)
        (comp (comp d.clause (embed f)) (embed natType)) := by
  rw [forall_iff d t f he, ← AllNum.reflect_rows]
  apply forall_congr'
  intro n
  obtain ⟨a, b, h⟩ := hf n
  rw [comp_apply, app_embed, h, clause_iff]
  rfl

theorem game_additive : Additive d.game := by
  rw [game_eq]
  exact enumeration_additive _

end Hstar.Observation.Completion.GoalCode
