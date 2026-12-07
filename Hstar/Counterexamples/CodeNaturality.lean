module

public import Hstar.Hereditary.CodeCasts

/-!
# Code casts are not natural in typed terms

The application rule gives one direction of naturality for every `e` fixed
at `c -> d`: `CAST d (e x) <= e (CAST c x)` (`IsCodeTerm.codeCast_app_le`).
The other direction fails already at the simplest code `a -> a`, whose cast
is SEMI, and for a closed typed `e` that is strict and preserves TOP.

Take `e = fun f y => f BOT`, typed at `(a -> a) -> a -> a`, and
`x = CI TOP = fun y => y TOP`. SEMI raises `x` to TOP because `x` is not
below I, so `e (SEMI x) = TOP`. But `e x = fun y => BOT TOP = BOT`, so
`SEMI (e x) = BOT`. The cast tests `x` on inputs that `e` never supplies.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior
open CodeCombinator

/-- `fun f y => f BOT`. -/
def botArgTerm : LambdaKappa 0 := .lam (.lam (.app (.var 1) .bot))

/-- The behavior `fun f y => f BOT`. -/
def botArg : Behavior := botArgTerm.denote Fin.elim0

theorem botArg_apply (f y : Behavior) : app (app botArg f) y = app f ⊥ := by
  rw [botArg, botArgTerm, LambdaKappa.denote_lam_apply, LambdaKappa.denote_lam_apply]
  change app f (Algebra.denote .bottom) = _
  rw [denote_bottom]

/-- `fun f y => f BOT` is fixed by the cast at `(a -> a) -> a -> a`. -/
theorem botArg_fixed :
    app (codeCast (codeArr (codeArr var var) (codeArr var var))) botArg = botArg :=
  codeCast_fixes_of_typed (c := .arrow (.arrow (Code.var 0) (Code.var 0))
      (.arrow (Code.var 0) (Code.var 0)))
    (.lam (.lam (.app (.var _ 1) (.bot _ _)))) rfl

theorem botArg_top : app botArg ⊤ = ⊤ := by
  apply ext
  intro y
  rw [botArg_apply, top_apply, top_apply]

theorem botArg_bot : app botArg ⊥ = ⊥ := by
  apply ext
  intro y
  rw [botArg_apply, bot_apply, bot_apply]

theorem botArg_box_top : app botArg (box ⊤) = ⊥ := by
  apply ext
  intro y
  rw [botArg_apply, box_apply, bot_apply, bot_apply]

/-- SEMI raises `CI TOP` to TOP. -/
theorem rawSemi_box_top : app rawSemi (box ⊤) = ⊤ := by
  have hI : app (box ⊤) (Algebra.denote .identity) = ⊤ := by
    rw [box_apply, Behavior.identity_apply]
  have hbox_ne : box ⊤ ≠ ⊥ := by
    intro h
    rw [h, bot_apply] at hI
    exact Behavior.bot_ne_top hI
  rw [rawSemi_eq_semiCandidate]
  rcases semiCandidate_range_rule (box ⊤) with h | h | h
  · exact h
  · exfalso
    have hle : box ⊤ ≤ Algebra.denote .identity := h ▸ semiCandidate_extensive (box ⊤)
    have h1 := app_mono hle (le_refl (Algebra.denote .identity))
    rw [hI, Behavior.identity_apply] at h1
    have h2 := app_mono h1 (le_refl (⊥ : Behavior))
    rw [top_apply, Behavior.identity_apply] at h2
    exact Behavior.bot_ne_top (le_antisymm bot_le h2)
  · exact absurd h hbox_ne

/-- Naturality fails: with `e = fun f y => f BOT` and `x = CI TOP`,
`e (SEMI x) = TOP` while `SEMI (e x) = BOT`. -/
theorem botArg_not_natural :
    ¬ app botArg (app rawSemi (box ⊤)) ≤ app rawSemi (app botArg (box ⊤)) := by
  rw [rawSemi_box_top, botArg_top, botArg_box_top, ← codeCast_semi,
    (IsCodeTerm.arr .var .var).bot]
  intro h
  exact Behavior.bot_ne_top (le_antisymm bot_le h)

/-- The naturality conjecture for code casts is false: there are code terms
`c` and `d`, a strict and TOP-preserving `e` fixed at `c -> d`, and an
input `x` with `e (CAST c x)` not below `CAST d (e x)`. -/
theorem codeCast_naturality_counterexample :
    ∃ c d e x : Behavior, IsCodeTerm c ∧ IsCodeTerm d ∧
      app (codeCast (codeArr c d)) e = e ∧ app e ⊤ = ⊤ ∧ app e ⊥ = ⊥ ∧
      ¬ app e (app (codeCast c) x) ≤ app (codeCast d) (app e x) := by
  refine ⟨codeArr var var, codeArr var var, botArg, box ⊤, .arr .var .var, .arr .var .var,
    botArg_fixed, botArg_top, botArg_bot, ?_⟩
  rw [codeCast_semi]
  exact botArg_not_natural

end Hstar.Hereditary
