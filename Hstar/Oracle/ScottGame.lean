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

def runCode := lam1 ((cst valid ⋆ v0) ⋆ (cst ScottTree.eval ⋆ (cst CODE ⋆ v0)))
def r := Algebra.comp rawBoox runCode
def matchTree := lam2 ((cst valid ⋆ v0) ⋆ (cst eqCode ⋆ (cst CODE ⋆ v1) ⋆ (cst CODE ⋆ v0)))

theorem run_apply (x : Behavior) :
    ap runCode x = ap (ap valid x) (ap ScottTree.eval (ap CODE x)) := by unfold runCode; beta

theorem r_code (t : Term) : ap r (tree t) = ap rawBoox (Algebra.denote t) := by
  rw [r, Behavior.comp_apply, run_apply, valid_code, id_app, cast_code, execute]

theorem match_apply (a x : Behavior) : ap (ap matchTree a) x =
    ap (ap valid x) (ap (ap eqCode (ap CODE a)) (ap CODE x)) := by unfold matchTree; beta

theorem valid_error {x : Behavior} (h : ap CODE x = TOP) : ap valid x = TOP := by
  rw [valid, Behavior.comp_apply, h, check, test_top]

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
    have hv : ap valid x = idB := by
      rw [valid, Behavior.comp_apply, hc]
      exact ((data alphabet).total_encode (toTree u)).2
    rw [hv, id_app, hc, eq_code]
    split
    next he =>
      subst u
      rw [hv, id_app, hc, execute] at hx
      exact .inr ⟨rfl, ((embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans hx⟩
    next => exact .inl rfl
  · rw [valid_error (embedding.injective ht), Behavior.top_apply, Behavior.rawBoox_top] at hx
    exact (hz hx).elim

def arena : Arena where
  pack := pack
  transition := r
  valid := valid
  matchCode := matchTree
  enumCode := enumCode
  transition_code t := by rw [pack_quote, r_code]
  valid_code t := by rw [pack_quote, valid_code]
  clash h := by rw [pack_quote, pack_quote]; exact valid_error (cast_clash h)
  probe_value t u := by
    rw [pack_quote, pack_quote, match_apply, valid_code, id_app, cast_code, cast_code, eq_code]
  probe_bound hz hx t := by rw [pack_quote]; exact probe_bound hz hx t
  enum_le f z := by simp only [pack_quote]; exact ScottTree.enum_le f z

abbrev M := arena.game
abbrev ME := app M (embed arena.extend)
abbrev ask := arena.ask

theorem code_eq (t : Term) : arena.code t = tree t := pack_quote t

theorem game_rule (x : Completion) :
    x ≤ M ↔ app (app (embed rawBoox) x) (embed r) ≤ ME := arena.game_rule x

theorem boxed (x : Completion) :
    app (embed (Algebra.denote .box)) x ≤ M ↔ app (embed r) x ≤ ME := arena.game_boxed x

theorem game_sharp (o : Ordinal.{0}) :
    arena.gameStage o = M ↔ QLess.cutoff ≤ o := arena.game_sharp o

theorem game_universal : Universal M := arena.game_universal
theorem ask_universal : Universal ask := arena.ask_universal

open Classical in
theorem ask_code (t : Term) : app ask (embed (tree t)) =
    if embed (box (tree t)) ≤ M then embed idB else embed ⊥ := by
  rw [← code_eq]
  exact arena.ask_code t

end Hstar.Observation.Completion.Structural
