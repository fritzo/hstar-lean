module

public import Hstar.Pomagma.AntichainTest
import Hstar.StrictPairCompleteness

/-! # A finite implementation of the completed antichain closure

One shift suffices inside the least closure. Every fixed point bounds
all its shifted versions, so finite head extraction either exposes an
error or supplies a lower bound for the indexed conflict test.
-/

@[expose] public section

namespace Hstar.Term

local infixl:75 " ⋆ " => Expr.app

def antichainStep : Term :=
  let f : Expr (Fin 1) := .var 0
  let bad := Expr.const .div ⋆
    (.const .j ⋆ (f ⋆ .const .bottom) ⋆ (f ⋆ .const .identity ⋆ .const .bottom))
  let shift := (Expr.var 1 ⋆ (.const .k ⋆ .var 0) ⋆ .const .bottom :
    Expr (Fin 2)).bindFin
  Expr.closeFin (Expr.const .j ⋆ (.const .j ⋆ bad ⋆ shift) ⋆ (.const .antichainTest ⋆ f)).bindFin

/-- Finite program for the closure with one incomparable point per arity. -/
def antichainCast : Term := .app .closure .antichainStep

end Hstar.Term

namespace Hstar.Pomagma.Completed

open Observation (Behavior Completion)
open Observation.Behavior

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "G" => (Algebra.denote Term.antichainStep : Behavior)
local notation "T" => (Algebra.denote Term.antichainTest : Behavior)
local notation "D" => (Algebra.denote Term.antichainCast : Behavior)

private theorem shift_one (x f : Behavior) :
    app (app (shiftRound 1) f) x = app (app f (app K x)) ⊥ := by
  rw [shiftRound_apply]
  rfl

private theorem shifts {f : Behavior} (h : app (shiftRound 1) f ≤ f) (n : Nat) :
    app (shiftRound n) f ≤ f := by
  induction n with
  | zero =>
    apply Behavior.le_of_app_le
    intro x
    rw [shiftRound_apply]
    exact le_rfl
  | succ n ih =>
    have he : app (shiftRound (n + 1)) f = app (shiftRound 1) (app (shiftRound n) f) := by
      apply Behavior.ext
      intro x
      rw [shift_one, shiftRound_apply, shiftRound_apply, List.replicate_succ', applyList_snoc,
        kPow_add]
      rfl
    exact he.trans_le ((app_mono le_rfl ih).trans h)

theorem antichainStep_apply (f : Behavior) :
    app G f = app div (app f ⊥ ⊔ app (app f I) ⊥) ⊔ app (shiftRound 1) f ⊔ app T f := by
  simp only [Term.antichainStep, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval,
    Fin.cases_zero, Algebra.j_apply, denote_bottom]
  refine congrArg (· ⊔ app T f) ?_
  refine congrArg (app div (app f ⊥ ⊔ app (app f I) ⊥) ⊔ ·) ?_
  apply Behavior.ext
  intro x
  rw [shift_one, Expr.eval_bindFin_apply]
  simp only [Algebra.eval, Fin.cases_zero, denote_bottom]
  rfl

theorem antichainCast_botApp (n : Nat) : app D (botApp n) = botApp n := by
  apply (closure_eq_iff G _).mpr
  have h : app (app (botApp n) I) ⊥ = ⊥ := by
    rw [botApp_apply]
    cases n with
    | zero => exact Behavior.identity_apply _
    | succ n =>
      rw [List.replicate_succ, applyList, Behavior.identity_apply, applyList_bot, bot_apply]
  rw [antichainStep_apply, botApp_bot, h, sup_idem, div_bot, shiftRound_botApp,
    antichainTest_botApp, bot_sup_eq, sup_bot_eq]

theorem antichainCast_fixed_iff (f : Behavior) :
    app D f = f ↔ f = ⊥ ∨ f = TOP ∨ ∃ n, f = botApp n := by
  constructor
  · intro hf
    by_cases hb : f = ⊥
    · exact .inl hb
    right
    by_cases ht : f = TOP
    · exact .inl ht
    right
    have h := (closure_eq_iff G f).mp hf
    rw [antichainStep_apply, sup_le_iff, sup_le_iff] at h
    have he : app f ⊥ ⊔ app (app f I) ⊥ = ⊥ := by
      by_contra hn
      exact ht (_root_.le_top.antisymm ((div_eq_top_of_ne_bot hn).ge.trans h.1.1))
    obtain ⟨hs, hi⟩ := sup_eq_bot_iff.mp he
    rcases strict_ne_bot_cases hb hs with ⟨p, hp⟩ | ⟨p, n, hn⟩
    · exact (hp (le_bot_iff.mp ((app_mono (app_mono (shifts h.1.2 p) le_rfl) le_rfl).trans_eq hi))).elim
    refine ⟨n, ?_⟩
    by_contra hne
    have htop := antichainTest_reject (hn.trans (shifts h.1.2 p)) hne
    exact ht (_root_.le_top.antisymm (htop.ge.trans h.2))
  · rintro (rfl | rfl | ⟨n, rfl⟩)
    · exact botApp_inf_eq_bot
        ((app_mono le_rfl _root_.bot_le).trans_eq (antichainCast_botApp 0))
        ((app_mono le_rfl _root_.bot_le).trans_eq (antichainCast_botApp 1))
    · exact _root_.le_top.antisymm (le_closure G _)
    · exact antichainCast_botApp n

theorem antichainCast_eq : Completion.embed D = antichainClosure := by
  have hl : Completion.embed D ≤ antichainClosure :=
    le_sSup ⟨D, rfl, fun n => (antichainCast_botApp n).le⟩
  apply le_antisymm hl
  apply sSup_le
  rintro _ ⟨g, rfl, hg⟩
  apply (Completion.embed_le_iff _ _).mpr
  apply Behavior.le_of_app_le
  intro x
  have h := (antichainCast_fixed_iff _).mp (closure_idempotent G x)
  change app D x = ⊥ ∨ app D x = TOP ∨ ∃ n, app D x = botApp n at h
  refine (app_mono le_rfl (show x ≤ app D x from le_closure G x)).trans ?_
  rcases h with he | he | ⟨n, he⟩
  · rw [he]
    exact (botApp_inf_eq_bot ((app_mono le_rfl _root_.bot_le).trans (hg 0))
      ((app_mono le_rfl _root_.bot_le).trans (hg 1))).le
  · rw [he]
    exact _root_.le_top
  · rw [he]
    exact hg n

theorem antichainClosure_definable : SKJDefinable antichainClosure :=
  ⟨D, antichainCast_eq⟩

/-- The separation holds already for the concrete contextual order. -/
theorem antichainCast_sampling :
    closure D = D ∧
      (∀ f : Behavior, ∀ᶠ b in Filter.atTop,
        app D (app (samplePair b) f) = app D (app aConstructor f)) ∧
      ¬ (Set.range (app D)).PartiallyWellOrderedOn (· ≥ ·) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Completion.embedding.injective
    change Completion.embed (app (Algebra.denote .closure) D) = Completion.embed D
    rw [← Completion.app_embed, antichainCast_eq]
    exact antichainClosure_isClosure
  · intro f
    refine (antichainClosure_eventually_sample (Completion.embed f)).mono fun b hb => ?_
    rw [← antichainCast_eq, Completion.app_embed, Completion.app_embed, Completion.app_embed,
      Completion.app_embed] at hb
    exact Completion.embedding.injective hb
  · intro hw
    have hmem (n : Nat) : botApp n ∈ Set.range (app D) := ⟨_, antichainCast_botApp n⟩
    obtain ⟨i, j, hij, hle⟩ := hw (fun n => ⟨botApp n, hmem n⟩)
    exact hij.ne (botApp_antichain hle).symm

end Hstar.Pomagma.Completed
