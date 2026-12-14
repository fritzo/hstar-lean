module

public import Hstar.Oracle.ScottCode
public import Hstar.Oracle.ScottEnum
public import Hstar.Oracle.GameStage
public import Hstar.Oracle.GameTest
public import Hstar.Oracle.Representation
import Hstar.Oracle.GameRules

/-! # The alternating game on structural SKJ trees -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Structural

open ScottTree ClosedLambda
open Behavior (box rawBoox)
open Plotkin (idB id_app)
local notation "ap" => Behavior.app
local notation "TOP" => (Top.top : Behavior)

def runCode := lam1 ((cst TESTCODE ⋆ v0) ⋆ (cst ScottTree.eval ⋆ (cst CODE ⋆ v0)))
def r := Algebra.comp rawBoox runCode
def matchTree := lam2 ((cst TESTCODE ⋆ v0) ⋆ (cst eqCode ⋆ (cst CODE ⋆ v1) ⋆ (cst CODE ⋆ v0)))

theorem run_apply (x : Behavior) :
    ap runCode x = ap (ap TESTCODE x) (ap ScottTree.eval (ap CODE x)) := by unfold runCode; beta

theorem r_code (t : Term) : ap r (tree t) = ap rawBoox (Algebra.denote t) := by
  rw [r, Behavior.comp_apply, run_apply, testcode_code, id_app, cast_code, execute]

theorem match_apply (a x : Behavior) : ap (ap matchTree a) x =
    ap (ap TESTCODE x) (ap (ap eqCode (ap CODE a)) (ap CODE x)) := by unfold matchTree; beta

theorem testcode_error {x : Behavior} (h : ap CODE x = TOP) : ap TESTCODE x = TOP := by
  rw [TESTCODE, Behavior.comp_apply, h, check, test_top]

theorem probe_bound {x : Behavior} {z : Completion} (hz : ¬ embed TOP ≤ z)
    (hx : embed (ap r x) ≤ z) (t : Term) :
    ap (ap matchTree (tree t)) x = ⊥ ∨
      ap (ap matchTree (tree t)) x = idB ∧ embed (Algebra.denote t) ≤ z := by
  rw [match_apply, cast_code]
  rw [r, Behavior.comp_apply, run_apply] at hx
  have h := cases_code (embed x)
  simp only [app_embed] at h
  rcases h with hb | ⟨u, hu⟩ | ht
  · exact .inl (by rw [embedding.injective hb, Behavior.bot_apply])
  · have hc := embedding.injective hu
    have hv : ap TESTCODE x = idB := by
      rw [TESTCODE, Behavior.comp_apply, hc]
      exact ((data alphabet).total_encode (toTree u)).2
    rw [hv, id_app, hc, eq_code]
    split
    next he =>
      subst u
      rw [hv, id_app, hc, execute] at hx
      exact .inr ⟨rfl, ((embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans hx⟩
    next => exact .inl rfl
  · rw [testcode_error (embedding.injective ht), Behavior.top_apply, Behavior.rawBoox_top] at hx
    exact (hz hx).elim

def arena : Arena where
  pack := pack
  transition := r
  valid := TESTCODE
  matchCode := matchTree
  enumCode := enumCode
  transition_code t := by rw [pack_quote, r_code]
  valid_code t := by rw [pack_quote, testcode_code]
  clash h := by rw [pack_quote, pack_quote]; exact testcode_error (cast_clash h)
  probe_value t u := by
    rw [pack_quote, pack_quote, match_apply, testcode_code, id_app, cast_code, cast_code, eq_code]
  probe_bound hz hx t := by rw [pack_quote]; exact probe_bound hz hx t
  enum_le f z := by simp only [pack_quote]; exact ScottTree.enum_le f z

abbrev WIN := arena.game
abbrev QWIN := app WIN (embed arena.extend)
abbrev TESTWIN := arena.ask

theorem code_eq (t : Term) : arena.code t = tree t := pack_quote t

theorem game_rule (x : Completion) :
    x ≤ WIN ↔ app (app (embed rawBoox) x) (embed r) ≤ QWIN := arena.game_rule x

theorem boxed (x : Completion) :
    app (embed (Algebra.denote .box)) x ≤ WIN ↔ app (embed r) x ≤ QWIN := arena.game_boxed x

theorem game_sharp (o : Ordinal.{0}) :
    arena.gameStage o = WIN ↔ QLess.cutoff ≤ o := arena.game_sharp o

theorem game_universal : Universal WIN := arena.game_universal
theorem testwin_universal : Universal TESTWIN := arena.ask_universal

open Classical in
theorem testwin_code (t : Term) : app TESTWIN (embed (tree t)) =
    if embed (box (tree t)) ≤ WIN then embed idB else embed ⊥ := by
  rw [← code_eq]
  exact arena.ask_code t

end Hstar.Observation.Completion.Structural
