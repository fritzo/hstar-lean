module

public import Hstar.Oracle.GoalCode
import Hstar.Oracle.CompletedLimits

/-! # A covariant conclusion allowing a choice of subgoals -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.GoalCode

open Hstar.ClosedLambda Hstar.QLess Hstar.PartrecCompiler
open Hstar.PlotkinFlat (decP decP_num)
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Behavior (box box_apply)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

variable (d : GoalCode)

def either := lam2 (cst (Algebra.denote .j) ⋆
  (cst (Algebra.denote .box) ⋆ (cst (Algebra.denote .pair) ⋆ v1 ⋆ v0)) ⋆
  (cst (Algebra.denote .box) ⋆ (cst (Algebra.denote .pair) ⋆ v0 ⋆ v1)))

def options := lam2 (cst either ⋆ v1 ⋆ (cst d.pack ⋆ (cst decP ⋆ v0)))

def extend := Algebra.comp Trees.rows d.options
def choice := box d.extend
def game := covariantSup (embed (bind d.transition)) (embed d.choice)

theorem choice_apply (x : Completion) : app (embed d.choice) x = app x (embed d.extend) := by
  approximate_completion
  exact box_apply _ _

theorem choice_le (p : Behavior → Prop) (z : Completion) :
    app (embed d.choice) (enumeration p) ≤ z ↔
      ∀ x, p x → ∀ t, embed (box (Algebra.pair x (d.code t))) ≤ z ∧
        embed (box (Algebra.pair (d.code t) x)) ≤ z := by
  have h (x : Behavior) (t : Term) : ap (ap d.options x) (num (encodeTerm t)) =
      box (Algebra.pair x (d.code t)) ⊔ box (Algebra.pair (d.code t) x) := by
    have hh (a b : Behavior) : ap (ap either a) b =
        box (Algebra.pair a b) ⊔ box (Algebra.pair b a) := by
      unfold either
      simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
      exact Behavior.j_apply _ _
    have ho (a b : Behavior) : ap (ap d.options a) b = ap (ap either a) (ap d.pack (ap decP b)) := by
      unfold options
      beta
    rw [ho, decP_num, hh]
    rfl
  rw [choice_apply, enumeration_apply]
  simp only [iSup_le_iff, extend, Behavior.comp_apply, Trees.embed_rows_le]
  refine forall_congr' fun x => imp_congr_right fun _ => ⟨fun hh t => ?_, fun hh n => ?_⟩
  · specialize hh (encodeTerm t)
    rwa [h, embed_sup, sup_le_iff] at hh
  · obtain ⟨t, rfl⟩ := encodeTerm_surjective n
    rw [h, embed_sup, sup_le_iff]
    exact hh t

theorem choice_proper (p : Behavior → Prop) :
    ¬ TOP ≤ app (embed d.choice) (enumeration p) := by
  have h (x : Behavior) : embed (box x) ≤ enumeration (fun _ => True) :=
    le_iSup_of_le x (le_iSup_of_le trivial le_rfl)
  exact fun ht => enumeration_proper (fun _ => True) (ht.trans
    ((d.choice_le p _).mpr fun _ _ _ => ⟨h _, h _⟩))

theorem game_le (p : Behavior → Prop)
    (h : ∀ x, embed (ap d.transition x) ≤ app (embed d.choice) (enumeration p) → p x) :
    d.game ≤ enumeration p := by
  apply sInf_le
  change ∀ y, app (embed (bind d.transition)) y ≤ app (embed d.choice) (enumeration p) → _
  have hh : ruleStep Set.univ (embed (bind d.transition)) (app (embed d.choice) (enumeration p)) ≤
      enumeration p := by
    rw [bind_residual _ (d.choice_proper p)]
    exact enumeration_le.mpr fun x hx => le_iSup_of_le x (le_iSup_of_le (h _ hx) le_rfl)
  exact fun y => ruleStep_le.mp hh y (Set.mem_univ _)

theorem proper_bound : ¬ TOP ≤ app (embed d.choice) d.game :=
  fun ht => d.choice_proper (fun _ => True)
    (ht.trans (app_mono le_rfl (d.game_le _ fun _ _ => trivial)))

def won (x : Behavior) := embed (ap d.transition x) ≤ app (embed d.choice) d.game

theorem game_eq : d.game = enumeration d.won :=
  (covariantSup_eq _ _).trans (bind_residual _ d.proper_bound)

theorem game_reflect (y : Completion) :
    y ≤ d.game ↔ app (embed (bind d.transition)) y ≤ app d.game (embed d.extend) := by
  rw [← choice_apply]
  exact (bind_additive _).reflect _ _

theorem game_box (x : Behavior) : embed (box x) ≤ d.game ↔ d.won x := by
  rw [game_reflect, app_embed, bind_box, ← choice_apply]
  rfl

theorem game_program (t : Term) : embed (box (d.code t)) ≤ d.game ↔
    embed (ap Behavior.rawBoox (Algebra.denote t)) ≤ app d.game (embed d.extend) := by
  rw [game_box, won, transition_code, choice_apply]

theorem choice_boox (p : Behavior → Prop) :
    app (embed Behavior.rawBoox) (app (embed d.choice) (enumeration p)) ≤
      app (embed d.choice) (enumeration p) := by
  have ha := additive_embed Behavior.rawBoox_bot Behavior.rawBoox_preservesJoin
  rw [ha.adjunction, choice_le]
  have h := (d.choice_le p _).mp le_rfl
  intro x hx t
  rw [← ha.adjunction, ← ha.adjunction, app_embed, app_embed, Behavior.rawBoox_box,
    Behavior.rawBoox_box]
  exact h _ hx t

theorem game_eval (t : Term) : embed (box (d.code t)) ≤ d.game ↔
    embed (Algebra.denote t) ≤ app (embed d.choice) d.game := by
  rw [game_program, ← choice_apply]
  refine ⟨fun h => ((embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans h, fun h => ?_⟩
  refine (embed_app_le le_rfl h).trans ?_
  rw [game_eq]
  exact d.choice_boox _

theorem probe_value (t u : Term) :
    ap (d.probe (encodeTerm t)) (d.code u) = if t = u then idB else ⊥ := by
  rw [probe, Behavior.comp_apply, tag_code, Reach.lookup_num]
  simp only [encodeTerm_injective.eq_iff]

private def check (p q : Behavior) := lam1 ((cst p ⋆ (v0 ⋆ cst K)) ⋆
  (cst q ⋆ (v0 ⋆ cst Behavior.falseSelector)))

private theorem check_pair (p q x y : Behavior) :
    ap (check p q) (Algebra.pair x y) = ap (ap p x) (ap q y) := by
  have h (z : Behavior) : ap (check p q) z =
      ap (ap p (ap z K)) (ap q (ap z Behavior.falseSelector)) := by unfold check; beta
  rw [h, Behavior.pair_k_apply, Behavior.pair_false_apply]

def fork (t u : Term) := embed (box (Algebra.pair (d.code t) (d.code u)))

theorem fork_elim (p : Behavior → Prop) (t u : Term)
    (h : d.fork t u ≤ app (embed d.choice) (enumeration p)) :
    (∃ x, p x ∧ ap (d.probe (encodeTerm t)) x ≠ ⊥) ∨
      (∃ x, p x ∧ ap (d.probe (encodeTerm u)) x ≠ ⊥) := by
  by_contra! hn
  let c := check (d.probe (encodeTerm t)) (d.probe (encodeTerm u))
  have ha := additive_embed (f := box c) (by rw [box_apply, Behavior.bot_apply])
    (by intro a b; rw [box_apply, Behavior.sup_app, box_apply, box_apply])
  have he : app (embed (box c)) (app (embed d.choice) (enumeration p)) ≤ BOT := by
    rw [ha.adjunction, choice_le]
    intro x hx v
    rw [← ha.adjunction, ← ha.adjunction]
    simp only [app_embed, box_apply, c, check_pair, hn.1 x hx, hn.2 x hx, Behavior.bot_apply,
      probe_value]
    split <;> simp [id_app, Behavior.bot_apply]
  have hh := (app_mono le_rfl h).trans he
  unfold c at hh
  rw [fork, app_embed, box_apply, box_apply, check_pair, probe_code, probe_code, id_app,
    embed_le_iff] at hh
  exact idB_ne_bot (le_antisymm hh _root_.bot_le)

theorem fork_iff (t u : Term) : d.fork t u ≤ app (embed d.choice) d.game ↔
    embed (box (d.code t)) ≤ d.game ∨ embed (box (d.code u)) ≤ d.game := by
  conv_lhs => rw [game_eq]
  constructor
  · intro h
    have win (a : Term) (x : Behavior) (hx : d.won x)
        (hp : ap (d.probe (encodeTerm a)) x ≠ ⊥) : embed (box (d.code a)) ≤ d.game :=
      (d.game_eval a).mpr (((d.probe_bound d.proper_bound hx a).resolve_left hp).2)
    rcases d.fork_elim _ _ _ h with ⟨x, hx, hp⟩ | ⟨x, hx, hp⟩
    · exact .inl (win _ x hx hp)
    · exact .inr (win _ x hx hp)
  · have h := (d.choice_le d.won _).mp le_rfl
    exact fun hh => hh.elim (fun ht => (h _ ((d.game_box _).mp ht) u).1)
      (fun hu => (h _ ((d.game_box _).mp hu) t).2)

open Classical in
theorem game_readout (t : Term) :
    app d.game (embed (d.probe (encodeTerm t))) =
      if embed (box (d.code t)) ≤ d.game then embed idB else BOT := by
  apply le_antisymm
  · conv_lhs => rw [game_eq, enumeration_apply]
    refine iSup_le fun x => iSup_le fun hx => ?_
    rcases d.probe_bound d.proper_bound hx t with hb | ⟨hi, ht⟩
    · rw [hb]; exact embed_bot_le _
    · rw [hi, ite_eq_left ((d.game_eval t).mpr ht)]
  · split
    next h =>
      have hh := app_mono h (le_refl (embed (d.probe (encodeTerm t))))
      rwa [app_embed, box_apply, probe_code] at hh
    next => exact embed_bot_le _

end Hstar.Observation.Completion.GoalCode
