module

public import Hstar.Oracle.GameTest
import Hstar.Oracle.FixedPointTest
public import Hstar.Oracle.GameStrength
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.QLessPredicates

/-! # Local rules for alternating subgoal programs -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.GoalCode

open Hstar.ClosedLambda Hstar.QLess Hstar.PartrecCompiler Hstar.EffectiveHierarchy
open Hstar.Quoting (quoteTerm denote_quoteTerm)
open Hstar.PlotkinFlat (decP decP_num)
open Hstar.Plotkin (idB idB_ne_bot)
open Behavior (box)
local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed idB

variable (d : GoalCode)

local notation "BOOX" => embed Behavior.rawBoox

theorem game_rule (y : Completion) : y ≤ d.game ↔
    app (app BOOX y) (embed d.transition) ≤ app d.game (embed d.extend) := by
  have he : app (embed (bind d.transition)) y = app (app BOOX y) (embed d.transition) := by
    approximate_completion
    exact bind_apply _ _
  rw [game_reflect, he]

theorem game_boxed (x : Completion) :
    app (embed (Algebra.denote .box)) x ≤ d.game ↔
      app (embed d.transition) x ≤ app d.game (embed d.extend) := by
  have he : app BOOX (app (embed (Algebra.denote .box)) x) =
      app (embed (Algebra.denote .box)) x := by
    approximate_completion
    exact Behavior.rawBoox_box _
  rw [game_rule, he, box_eval]

theorem game_boox : app BOOX d.game = d.game := by
  have hi (x : Completion) : app BOOX (app BOOX x) = app BOOX x := by
    approximate_completion
    exact Behavior.rawBoox_idempotent _
  have he (x : Completion) : x ≤ app BOOX x := by
    approximate_completion
    exact Behavior.rawBoox_extensive _
  apply le_antisymm _ (he _)
  rw [game_rule, hi]
  exact (d.game_rule _).mp le_rfl

theorem game_ground : app d.game (embed d.transition) ≤ app d.game (embed d.extend) := by
  have h := (d.game_rule _).mp le_rfl
  rwa [game_boox] at h

def verdict (t : Term) := app d.ask (embed (d.code t))

theorem verdict_iff (t : Term) :
    d.verdict t = I ↔ embed (Algebra.denote t) ≤ app (embed d.choice) d.game := by
  classical
  rw [verdict, ask_code, game_eval]
  have h : BOT ≠ I := fun hh => idB_ne_bot (embedding.injective hh.symm)
  split <;> simp_all

theorem leaf : d.verdict .bottom = I := by
  rw [verdict_iff, Behavior.denote_bottom]
  exact embed_bot_le _

theorem contradiction : d.verdict .top = BOT := by
  classical
  rw [verdict, ask_code, game_eval, Behavior.denote_top, ite_eq_right d.proper_bound]

theorem ask_bot : app d.ask BOT = BOT :=
  le_antisymm ((app_mono le_rfl (embed_bot_le _)).trans_eq d.contradiction) (embed_bot_le _)

theorem both (t u : Term) : d.verdict (.app (.app .j t) u) =
    app (d.verdict t) (d.verdict u) := by
  classical
  have he : (Algebra.denote (.app (.app .j t) u) : Behavior) = Algebra.denote t ⊔ Algebra.denote u :=
    Behavior.j_apply _ _
  simp only [verdict, ask_code, game_eval, he, embed_sup, sup_le_iff]
  split_ifs <;> simp_all [identity_apply, bot_apply]

def alternative (t u : Term) := Term.app .box (.app (.app .pair
  (.app (termOf d.pack) (quoteTerm t))) (.app (termOf d.pack) (quoteTerm u)))

theorem alternative_eq (t u : Term) :
    embed (Algebra.denote (d.alternative t u)) = d.fork t u := by
  change embed (box (Algebra.pair
    (ap (Algebra.denote (termOf d.pack)) (Algebra.denote (quoteTerm t)))
    (ap (Algebra.denote (termOf d.pack)) (Algebra.denote (quoteTerm u))))) = _
  rw [denote_termOf, denote_quoteTerm, denote_quoteTerm]
  rfl

theorem either_way (t u : Term) : d.verdict (d.alternative t u) = d.verdict t ⊔ d.verdict u := by
  classical
  rw [verdict, ask_code, game_eval, alternative_eq, fork_iff, verdict, verdict, ask_code, ask_code]
  split_ifs <;> simp_all [sup_eq_left.mpr (embed_bot_le I), sup_eq_right.mpr (embed_bot_le I)]

theorem ask_answers (p : ℕ → Prop) (h : Coanalytic p) : Answers d.ask p := by
  classical
  obtain ⟨edge, root, hedge, hroot, ha⟩ := h.has_computable_accessibility
  obtain ⟨a, he⟩ := Trees.exists_computesChild hedge.to_comp
  have ht : Primrec fun n => encodeTerm (d.diagonal.goal a (root n)) :=
    primrec_appIndex.comp (Primrec.const (encodeTerm (Quoting.fixTerm (d.diagonal.family a))))
      (primrec_encodeNum.comp hroot)
  obtain ⟨b, hb⟩ := Trees.realizes_nat ht.to_comp
  refine ⟨Algebra.comp d.pack (Algebra.comp decP b), fun n => ?_⟩
  rw [Behavior.comp_apply, Behavior.comp_apply, hb, decP_num]
  change app d.ask (embed (d.code _)) = _
  rw [ask_code, game_accessible _ he, ← ha]

theorem ask_universal : Universal d.ask := by
  have h : Relative d.game d.ask := by
    let body := lam2 (cst Behavior.rawSemi ⋆ ((cst TestingLogic.Testable.natTest ⋆
      (cst TestingLogic.Testable.natType ⋆ (cst d.tag ⋆ v0))) ⋆ (v1 ⋆ (cst d.matchCode ⋆ v0))))
    refine ⟨body, ext_app fun x => ?_⟩
    rw [ask, comp_apply, inspect, subs_apply, comp_apply, AllNum.test, comp_apply, comp_apply]
    generalize d.game = y
    approximate_completion
    unfold body
    beta
  exact fun x => ⟨fun hx => (d.game_universal x).mp (h.trans hx),
    fun hx => hx.relative d.ask_answers⟩

/-- A program whose sole obligation offers itself on both sides. -/
def loop := Quoting.fixTerm (Algebra.comp (Algebra.denote .box) d.double)

theorem loop_eq : embed (Algebra.denote d.loop) = d.fork d.loop d.loop := by
  conv_lhs => rw [loop, Quoting.denote_fixTerm, Behavior.comp_apply, double_quote]
  rfl

theorem loop_loses : d.verdict d.loop = BOT := by
  classical
  let p := fun x => ap (d.probe (encodeTerm d.loop)) x = ⊥
  have h : d.game ≤ enumeration p := by
    apply game_le
    intro x hx
    by_contra hn
    have ht := ((d.probe_bound (d.choice_proper p) hx d.loop).resolve_left hn).2
    rw [loop_eq] at ht
    obtain ⟨y, hy, hp⟩ := or_self_iff.mp (d.fork_elim _ _ _ ht)
    exact hp hy
  rw [verdict, ask_code, game_eval, loop_eq]
  apply ite_eq_right
  intro hf
  obtain ⟨y, hy, hp⟩ := or_self_iff.mp (d.fork_elim _ _ _ (hf.trans (app_mono le_rfl h)))
  exact hp hy

end Hstar.Observation.Completion.GoalCode
