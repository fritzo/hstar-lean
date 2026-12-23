module

public import Hstar.Pomagma.BotAdjoint
import Hstar.Semi

/-! # A finite test for conflicts with an indexed bottom application

Carry three values at index n: application to n bottoms, the identity
under n constant functions, and the right adjoint. Each recursive step
uses the detector at this index and advances the three values together.
-/

@[expose] public section

namespace Hstar.Term

local infixl:75 " ⋆ " => Expr.app

def antichainTestBody : Term :=
  let recCall : Expr (Fin 5) := .var 4
  let b : Expr (Fin 5) := .var 3
  let k : Expr (Fin 5) := .var 2
  let u : Expr (Fin 5) := .var 1
  let f : Expr (Fin 5) := .var 0
  let b' := Expr.const .c ⋆ b ⋆ .const .bottom
  let k' := Expr.const .k ⋆ k
  let u' := Expr.const .b ⋆ .const .botLift ⋆ u
  let detect := b' ⋆ (f ⋆ k ⋆ k')
  let fail := Expr.const .semiCandidate ⋆ (.const .b ⋆ f ⋆ u) ⋆ .const .bottom
  let body := Expr.const .j ⋆ (detect ⋆ fail) ⋆ (recCall ⋆ b' ⋆ k' ⋆ u' ⋆ f)
  Expr.closeFin body.bindFin.bindFin.bindFin.bindFin.bindFin

opaque antichainTestWrapped : {t : Term // t = antichainTestBody} := ⟨_, rfl⟩

def antichainTestStep : Term := antichainTestWrapped.1

theorem antichainTestStep_def : antichainTestStep = antichainTestBody := antichainTestWrapped.2

def antichainTest : Term :=
  .app (.app (.app (.app .leastFixedPoint .antichainTestStep) .identity) .identity) .identity

end Hstar.Term

namespace Hstar.Pomagma.Completed

open Observation (Behavior)
open Observation.Behavior

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "step" => (Algebra.denote Term.antichainTestStep : Behavior)

noncomputable def conflict (n : Nat) (f : Behavior) : Behavior :=
  app (app (det n) f) (app (app semiCandidate (Algebra.comp f (botRight n))) ⊥)

private noncomputable def runTest (r : Behavior) (n : Nat) (f : Behavior) : Behavior :=
  app (app (app (app r (botApp n)) (kPow n I)) (botRight n)) f

private theorem advance (n : Nat) :
    app (app C (botApp n)) ⊥ = botApp (n + 1) := by
  apply Behavior.ext
  intro z
  rw [show app (app (app C (botApp n)) ⊥) z = app (app (botApp n) z) ⊥ from
    Algebra.c_apply _ _ _, botApp_apply, botApp_apply, List.replicate_succ', applyList_snoc]

private theorem step_apply (r : Behavior) (n : Nat) (f : Behavior) :
    runTest (app step r) n f = conflict n f ⊔ runTest r (n + 1) f := by
  unfold runTest conflict
  simp only [Term.antichainTestStep_def, Term.antichainTestBody, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_semiCandidate, denote_bottom, Algebra.j_apply]
  rw [det_apply, ← botApp_apply, ← advance n]
  rfl

private theorem test_initial (f : Behavior) :
    app (Algebra.denote .antichainTest) f = runTest (fixed step) 0 f := by
  change runTest (app (Algebra.denote .leastFixedPoint) step) 0 f = _
  rw [leastFixedPoint_apply]

theorem antichainTest_le_iff (f z : Behavior) :
    app (Algebra.denote .antichainTest) f ≤ z ↔ ∀ n, conflict n f ≤ z := by
  rw [test_initial]
  have eq (n : Nat) : runTest (fixed step) n f = conflict n f ⊔ runTest (fixed step) (n + 1) f := by
    conv_lhs => rw [fixed_unfold]
    exact step_apply _ _ _
  constructor
  · intro h n
    have hb : runTest (fixed step) n f ≤ z := by
      induction n with
      | zero => exact h
      | succ n ih => exact (le_sup_right.trans_eq (eq n).symm).trans ih
    exact (le_sup_left.trans_eq (eq n).symm).trans hb
  intro h
  have ht (m n : Nat) : runTest (unfold step m) n f ≤ z := by
    induction m generalizing n with
    | zero =>
      simp only [unfold, runTest, bot_apply]
      exact _root_.bot_le
    | succ m ih =>
      rw [unfold, step_apply]
      exact sup_le (h n) (ih (n + 1))
  obtain ⟨a, ha⟩ := ofCode_surjective I
  obtain ⟨b, hb⟩ := ofCode_surjective f
  have hc := fixed_context_le_iff_unfold step z
    (.appLeft (.appLeft (.appLeft (.appLeft .hole a) a) a) b)
  simp only [Observation.Context.act, ha, hb] at hc
  exact hc.mpr fun m => ht m 0

theorem antichainTest_botApp (k : Nat) :
    app (Algebra.denote .antichainTest) (botApp k) = ⊥ := by
  apply le_bot_iff.mp
  rw [antichainTest_le_iff]
  intro n
  unfold conflict
  by_cases e : k = n
  · subst k
    rw [det_botApp_self, Behavior.identity_apply]
    have h := (le_botApp_iff n _).mp le_rfl
    exact (app_mono ((app_mono le_rfl h).trans_eq semiCandidate_identity) le_rfl).trans_eq
      (Behavior.identity_apply _)
  · rw [det_botApp_ne e, bot_apply]

theorem antichainTest_reject {n : Nat} {f : Behavior} (h : botApp n ≤ f) (hne : f ≠ botApp n) :
    app (Algebra.denote .antichainTest) f = Top.top := by
  have hd : I ≤ app (det n) f := (det_botApp_self n).ge.trans (app_mono le_rfl h)
  have ht := semiCandidate_raise (mt (le_botApp_iff n f).mpr (fun e => hne (le_antisymm e h)))
  have hc := (antichainTest_le_iff f _).mp le_rfl n
  rw [conflict, ht, top_apply] at hc
  exact _root_.le_top.antisymm ((Behavior.identity_apply _).ge.trans ((app_mono hd le_rfl).trans hc))

end Hstar.Pomagma.Completed
