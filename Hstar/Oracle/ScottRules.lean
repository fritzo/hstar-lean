module

public import Hstar.Oracle.ScottGame
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.FixedPointTest
import Hstar.Oracle.Semantic
import Hstar.Oracle.Callback
import Hstar.Oracle.GameRules

/-! # Low-arity laws for the structural game on all completed inputs -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Structural

open ScottTree
open Behavior (box rawBoox)
local notation "ap" => Behavior.app
local notation "TOP" => embed (Top.top : Behavior)
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed Plotkin.idB
local notation "R" => embed r
local notation "C" => embed CODE
local notation "V" => embed valid
local notation "B" => embed rawBoox
local notation "BOX" => embed (Algebra.denote Term.box)

theorem me_eq : ME = app (embed arena.choice) M := (arena.choice_apply M).symm

theorem me_proper : ¬ TOP ≤ ME := by rw [me_eq]; exact arena.proper_bound

theorem me_boox : app B ME = ME := by
  apply le_antisymm
  · rw [me_eq, M, arena.game_eq]
    exact arena.choice_boox _
  · generalize ME = y
    approximate_completion
    exact Behavior.rawBoox_extensive _

theorem me_additive : Additive ME := by
  have h : ME = enumeration (fun a => embed (box a) ≤ ME) := by
    refine le_antisymm ?_ (enumeration_le.mpr fun _ ha => ha)
    conv_lhs => rw [← me_boox, ← iSup_embed_below ME]
    rw [app_directed_embed _ (below_directed ME)]
    refine iSup_le fun a => ?_
    rw [app_embed]
    refine boox_le ?_ fun b hb => ?_
    · intro he
      exact me_proper ((congrArg embed he).ge.trans ((embed_app_le le_rfl a.property).trans_eq me_boox))
    · exact le_iSup_of_le b (le_iSup_of_le (((embed_le_iff _ _).mpr hb).trans
        ((embed_app_le le_rfl a.property).trans_eq me_boox)) le_rfl)
  rw [h]
  exact enumeration_additive _

theorem run_eq (x : Completion) :
    app (embed runCode) x = app (app V x) (app (embed ScottTree.eval) (app C x)) := by
  approximate_completion
  exact run_apply _

theorem r_eq (x : Completion) : app R x = app B (app (embed runCode) x) := by
  approximate_completion
  exact Behavior.comp_apply _ _ _

theorem r_cast (x : Completion) : app R (app C x) = app R x := by
  rw [r_eq, r_eq, run_eq, run_eq, valid_apply, valid_apply, idem]

theorem ask_cast (x : Completion) : app ask (app C x) = app ask x := by
  have hm : app (embed arena.matchCode) (app C x) = app (embed arena.matchCode) x := by
    approximate_completion
    apply Behavior.ext
    intro y
    change ap (ap matchTree (ap CODE _)) y = ap (ap matchTree _) y
    rw [match_apply, match_apply, show ∀ a, ap CODE (ap CODE a) = ap CODE a from
      (data alphabet).isClosure.idempotent]
  have hv : app (embed arena.valid) (app C x) = app (embed arena.valid) x := by
    change app V (app C x) = app V x
    rw [valid_apply, valid_apply, idem]
  rw [ask, arena.ask_apply, arena.ask_apply, hv, hm]

theorem partial_input {x : Completion} (h : app V x = BOT) :
    app R x = BOT ∧ app ask x = BOT := by
  constructor
  · rw [r_eq, run_eq, h, bot_apply, app_embed, Behavior.rawBoox_bot]
  · change app (embed arena.valid) x = BOT at h
    rw [ask, arena.ask_apply, h, bot_apply, app_embed, QLess.rawSemi_bot]

theorem rejected {x : Completion} (h : app C x = TOP) :
    app R x = TOP ∧ app ask x = TOP := by
  have hv := (error _).mpr h
  constructor
  · rw [r_eq, run_eq, hv, top_apply, app_embed, Behavior.rawBoox_top]
  · change app (embed arena.valid) x = TOP at hv
    rw [ask, arena.ask_apply, hv, top_apply, app_embed, QLess.rawSemi_top]

theorem r_reject {x : Completion} (h : ¬ x ≤ embed envelope) : app R x = TOP :=
  (rejected (reject_outside h)).1

theorem boox_reject {x : Completion} (h : ¬ x ≤ embed (box (Top.top : Behavior))) :
    app B x = TOP := by
  by_contra hn
  apply h
  rw [← iSup_embed_below x]
  refine iSup_le fun a =>
    ((embed_le_iff _ _).mpr (Behavior.rawBoox_extensive a.val)).trans (boox_le ?_ fun b _ => ?_)
  · exact fun he => hn (le_antisymm (le_embed_top _)
      ((congrArg embed he).ge.trans (embed_app_le le_rfl a.property)))
  · exact (embed_le_iff _ _).mpr
      (Behavior.app_mono (le_refl (Algebra.denote Term.box)) _root_.le_top)

theorem r_output_reject {x : Completion}
    (h : ¬ app (embed runCode) x ≤ embed (box (Top.top : Behavior))) : app R x = TOP := by
  rw [r_eq, boox_reject h]

theorem m_envelope : M ≤ embed (box envelope) := by
  rw [M, arena.game_eq, enumeration_le]
  intro a ha
  have h : embed a ≤ embed envelope := by
    by_contra hn
    apply me_proper
    rw [← r_reject hn, me_eq, app_embed]
    exact ha
  exact (embed_le_iff _ _).mpr (Behavior.app_mono (le_refl (Algebra.denote Term.box))
    ((embed_le_iff _ _).mp h))

theorem bridge (x : Completion) :
    app BOX x ≤ M ↔ app V x ≤ app ask x ∧ app ask x ≤ I := by
  classical
  rw [boxed]
  rcases cases_code x with hb | ⟨t, ht⟩ | he
  · obtain ⟨hr, ha⟩ := partial_input hb
    rw [hr, ha, hb]
    exact iff_of_true (embed_bot_le _) ⟨le_rfl, embed_bot_le _⟩
  · have hv := (passing x).mpr ⟨t, ht⟩
    rw [← r_cast x, ← ask_cast x, ht, hv, ask_code, ← boxed, app_embed]
    change embed (box (tree t)) ≤ M ↔ _
    split
    next h => exact iff_of_true h ⟨le_rfl, le_rfl⟩
    next h => exact iff_of_false h (fun hh =>
      Plotkin.idB_ne_bot (le_bot_iff.mp ((embed_le_iff _ _).mp hh.1)))
  · obtain ⟨hr, ha⟩ := rejected he
    rw [hr, ha]
    exact iff_of_false me_proper (fun hh =>
      TestingLogic.Verdict.identity_ne_top (top_le_iff.mp ((embed_le_iff _ _).mp hh.2)))

theorem ask_le_valid (x : Completion) : app ask x ≤ app V x := by
  classical
  rcases cases_code x with hb | ⟨t, ht⟩ | he
  · rw [(partial_input hb).2, hb]
  · rw [← ask_cast x, ht, ask_code, (passing x).mpr ⟨t, ht⟩]
    split
    · exact le_rfl
    · exact embed_bot_le _
  · rw [(error x).mpr he]
    exact le_embed_top _

theorem membership (x : Completion) :
    app BOX x ≤ M ↔ app ask x = app V x ∧ app ask x ≤ I := by
  rw [bridge]
  exact and_congr_left' ⟨le_antisymm (ask_le_valid x), Eq.ge⟩

/-- Mapping the closure through the whole semiset changes no callback. -/
theorem map_cast (f : Completion) : app M (comp f C) = app M f := by
  apply le_antisymm
  · conv_lhs => rw [M, arena.game_eq, enumeration_callback]
    refine iSup_le fun x => iSup_le fun hx => ?_
    have h : app BOX (embed x) ≤ M := by rw [app_embed]; exact (arena.game_box x).mpr hx
    have hc : app BOX (app C (embed x)) ≤ M := by rwa [boxed, r_cast, ← boxed]
    rw [comp_apply, ← box_eval]
    exact app_mono hc le_rfl
  · rw [M, arena.game_eq, enumeration_callback, enumeration_callback]
    refine iSup_mono fun x => iSup_mono fun _ => ?_
    rw [comp_apply]
    exact app_mono le_rfl (extensive _)

/-- A proper cast cannot strictly extend a finite program. -/
theorem maximal (t : Term) {x : Completion} (h : embed (tree t) ≤ x) :
    app C x = embed (tree t) ∨ app C x = TOP := by
  rcases cases_code x with hb | ⟨u, hu⟩ | he
  · have hi := app_mono (le_refl V) h
    rw [app_embed, valid_code, hb, embed_le_iff] at hi
    exact (Plotkin.idB_ne_bot (le_bot_iff.mp hi)).elim
  · have eq := discrete t u ((embed_le_iff _ _).mp (h.trans ((extensive _).trans_eq hu)))
    exact .inl (eq.symm ▸ hu)
  · exact .inr he

theorem me_envelope : ME ≤ embed (box (Algebra.pair envelope envelope)) := by
  rw [me_eq, M, arena.game_eq, arena.choice_le]
  have low (x : Behavior) (hx : arena.won x) : x ≤ envelope := by
    apply (embed_le_iff _ _).mp
    by_contra hn
    apply me_proper
    rw [← r_reject hn, me_eq, app_embed]
    exact hx
  have tree_le (t : Term) : arena.code t ≤ envelope := by
    apply (embed_le_iff _ _).mp
    by_contra hn
    have h := reject_outside hn
    have ht := (error _).mpr h
    rw [code_eq, app_embed, valid_code] at ht
    exact TestingLogic.Verdict.identity_ne_top (embedding.injective ht)
  have pair_le {x y : Behavior} (hx : x ≤ envelope) (hy : y ≤ envelope) :
      embed (box (Algebra.pair x y)) ≤ embed (box (Algebra.pair envelope envelope)) :=
    (embed_le_iff _ _).mpr (Behavior.app_mono (le_refl (Algebra.denote Term.box))
      (Behavior.app_mono (Behavior.app_mono (le_refl (Algebra.denote Term.pair)) hx) hy))
  exact fun x hx t => ⟨pair_le (low x hx) (tree_le t), pair_le (tree_le t) (low x hx)⟩

/-- Universal branching over syntax itself. A row may refer to its own program. -/
theorem all_code (t : Term) (f : Behavior)
    (h : Algebra.denote t = ap enumCode (Algebra.comp (Algebra.denote Term.box) f)) :
    app ask (embed (tree t)) = I ↔ ∀ u, embed (box (ap f (tree u))) ≤ ME := by
  rw [← code_eq, me_eq]
  change arena.verdict t = I ↔ _
  rw [arena.verdict_iff, h, enum_le]
  simp only [Behavior.comp_apply]
  rfl

end Hstar.Observation.Completion.Structural
