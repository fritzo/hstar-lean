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
local notation "V" => embed TESTCODE
local notation "B" => embed rawBoox
local notation "BOX" => embed (Algebra.denote Term.box)

theorem qwin_eq : QWIN = app (embed arena.choice) WIN := (arena.choice_apply WIN).symm

theorem qwin_proper : ¬ TOP ≤ QWIN := by rw [qwin_eq]; exact arena.proper_bound

theorem boox_qwin : app B QWIN = QWIN := by
  apply le_antisymm
  · rw [qwin_eq, WIN, arena.game_eq]
    exact arena.choice_boox _
  · generalize QWIN = y
    approximate_completion
    exact Behavior.rawBoox_extensive _

theorem qwin_additive : Additive QWIN := by
  have h : QWIN = enumeration (fun a => embed (box a) ≤ QWIN) := by
    refine le_antisymm ?_ (enumeration_le.mpr fun _ ha => ha)
    conv_lhs => rw [← boox_qwin, ← iSup_embed_below QWIN]
    rw [app_directed_embed _ (below_directed QWIN)]
    refine iSup_le fun a => ?_
    rw [app_embed]
    refine boox_le ?_ fun b hb => ?_
    · intro he
      exact qwin_proper ((congrArg embed he).ge.trans ((embed_app_le le_rfl a.property).trans_eq boox_qwin))
    · exact le_iSup_of_le b (le_iSup_of_le (((embed_le_iff _ _).mpr hb).trans
        ((embed_app_le le_rfl a.property).trans_eq boox_qwin)) le_rfl)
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
  rw [r_eq, r_eq, run_eq, run_eq, testcode_apply, testcode_apply, idem]

theorem testwin_cast (x : Completion) : app TESTWIN (app C x) = app TESTWIN x := by
  have hm : app (embed arena.matchCode) (app C x) = app (embed arena.matchCode) x := by
    approximate_completion
    apply Behavior.ext
    intro y
    change ap (ap matchTree (ap CODE _)) y = ap (ap matchTree _) y
    rw [match_apply, match_apply, show ∀ a, ap CODE (ap CODE a) = ap CODE a from
      (data alphabet).isClosure.idempotent]
  have hv : app (embed arena.valid) (app C x) = app (embed arena.valid) x := by
    change app V (app C x) = app V x
    rw [testcode_apply, testcode_apply, idem]
  rw [TESTWIN, arena.ask_apply, arena.ask_apply, hv, hm]

theorem partial_input {x : Completion} (h : app V x = BOT) :
    app R x = BOT ∧ app TESTWIN x = BOT := by
  constructor
  · rw [r_eq, run_eq, h, bot_apply, app_embed, Behavior.rawBoox_bot]
  · change app (embed arena.valid) x = BOT at h
    rw [TESTWIN, arena.ask_apply, h, bot_apply, app_embed, QLess.rawSemi_bot]

theorem rejected {x : Completion} (h : app C x = TOP) :
    app R x = TOP ∧ app TESTWIN x = TOP := by
  have hv := (error _).mpr h
  constructor
  · rw [r_eq, run_eq, hv, top_apply, app_embed, Behavior.rawBoox_top]
  · change app (embed arena.valid) x = TOP at hv
    rw [TESTWIN, arena.ask_apply, hv, top_apply, app_embed, QLess.rawSemi_top]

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

theorem win_envelope : WIN ≤ embed (box envelope) := by
  rw [WIN, arena.game_eq, enumeration_le]
  intro a ha
  have h : embed a ≤ embed envelope := by
    by_contra hn
    apply qwin_proper
    rw [← r_reject hn, qwin_eq, app_embed]
    exact ha
  exact (embed_le_iff _ _).mpr (Behavior.app_mono (le_refl (Algebra.denote Term.box))
    ((embed_le_iff _ _).mp h))

theorem bridge (x : Completion) :
    app BOX x ≤ WIN ↔ app V x ≤ app TESTWIN x ∧ app TESTWIN x ≤ I := by
  classical
  rw [boxed]
  rcases cases_code x with hb | ⟨t, ht⟩ | he
  · obtain ⟨hr, ha⟩ := partial_input hb
    rw [hr, ha, hb]
    exact iff_of_true (embed_bot_le _) ⟨le_rfl, embed_bot_le _⟩
  · have hv := (passing x).mpr ⟨t, ht⟩
    rw [← r_cast x, ← testwin_cast x, ht, hv, testwin_code, ← boxed, app_embed]
    change embed (box (tree t)) ≤ WIN ↔ _
    split
    next h => exact iff_of_true h ⟨le_rfl, le_rfl⟩
    next h => exact iff_of_false h (fun hh =>
      Plotkin.idB_ne_bot (le_bot_iff.mp ((embed_le_iff _ _).mp hh.1)))
  · obtain ⟨hr, ha⟩ := rejected he
    rw [hr, ha]
    exact iff_of_false qwin_proper (fun hh =>
      TestingLogic.Verdict.identity_ne_top (top_le_iff.mp ((embed_le_iff _ _).mp hh.2)))

theorem testwin_le_testcode (x : Completion) : app TESTWIN x ≤ app V x := by
  classical
  rcases cases_code x with hb | ⟨t, ht⟩ | he
  · rw [(partial_input hb).2, hb]
  · rw [← testwin_cast x, ht, testwin_code, (passing x).mpr ⟨t, ht⟩]
    split
    · exact le_rfl
    · exact embed_bot_le _
  · rw [(error x).mpr he]
    exact le_embed_top _

theorem membership (x : Completion) :
    app BOX x ≤ WIN ↔ app TESTWIN x = app V x ∧ app TESTWIN x ≤ I := by
  rw [bridge]
  exact and_congr_left' ⟨le_antisymm (testwin_le_testcode x), Eq.ge⟩

/-- Mapping the closure through the whole semiset changes no callback. -/
theorem map_cast (f : Completion) : app WIN (comp f C) = app WIN f := by
  apply le_antisymm
  · conv_lhs => rw [WIN, arena.game_eq, enumeration_callback]
    refine iSup_le fun x => iSup_le fun hx => ?_
    have h : app BOX (embed x) ≤ WIN := by rw [app_embed]; exact (arena.game_box x).mpr hx
    have hc : app BOX (app C (embed x)) ≤ WIN := by rwa [boxed, r_cast, ← boxed]
    rw [comp_apply, ← box_eval]
    exact app_mono hc le_rfl
  · rw [WIN, arena.game_eq, enumeration_callback, enumeration_callback]
    refine iSup_mono fun x => iSup_mono fun _ => ?_
    rw [comp_apply]
    exact app_mono le_rfl (extensive _)

/-- A proper cast cannot strictly extend a finite program. -/
theorem maximal (t : Term) {x : Completion} (h : embed (tree t) ≤ x) :
    app C x = embed (tree t) ∨ app C x = TOP := by
  rcases cases_code x with hb | ⟨u, hu⟩ | he
  · have hi := app_mono (le_refl V) h
    rw [app_embed, testcode_code, hb, embed_le_iff] at hi
    exact (Plotkin.idB_ne_bot (le_bot_iff.mp hi)).elim
  · have eq := discrete t u ((embed_le_iff _ _).mp (h.trans ((extensive _).trans_eq hu)))
    exact .inl (eq.symm ▸ hu)
  · exact .inr he

theorem qwin_envelope : QWIN ≤ embed (box (Algebra.pair envelope envelope)) := by
  rw [qwin_eq, WIN, arena.game_eq, arena.choice_le]
  have low (x : Behavior) (hx : arena.won x) : x ≤ envelope := by
    apply (embed_le_iff _ _).mp
    by_contra hn
    apply qwin_proper
    rw [← r_reject hn, qwin_eq, app_embed]
    exact hx
  have tree_le (t : Term) : arena.code t ≤ envelope := by
    apply (embed_le_iff _ _).mp
    by_contra hn
    have h := reject_outside hn
    have ht := (error _).mpr h
    rw [code_eq, app_embed, testcode_code] at ht
    exact TestingLogic.Verdict.identity_ne_top (embedding.injective ht)
  have pair_le {x y : Behavior} (hx : x ≤ envelope) (hy : y ≤ envelope) :
      embed (box (Algebra.pair x y)) ≤ embed (box (Algebra.pair envelope envelope)) :=
    (embed_le_iff _ _).mpr (Behavior.app_mono (le_refl (Algebra.denote Term.box))
      (Behavior.app_mono (Behavior.app_mono (le_refl (Algebra.denote Term.pair)) hx) hy))
  exact fun x hx t => ⟨pair_le (low x hx) (tree_le t), pair_le (tree_le t) (low x hx)⟩

/-- Universal branching over syntax itself. A row may refer to its own program. -/
theorem all_code (t : Term) (f : Behavior)
    (h : Algebra.denote t = ap enumCode (Algebra.comp (Algebra.denote Term.box) f)) :
    app TESTWIN (embed (tree t)) = I ↔ ∀ u, embed (box (ap f (tree u))) ≤ QWIN := by
  rw [← code_eq, qwin_eq]
  change arena.verdict t = I ↔ _
  rw [arena.verdict_iff, h, enum_le]
  simp only [Behavior.comp_apply]
  rfl

end Hstar.Observation.Completion.Structural
