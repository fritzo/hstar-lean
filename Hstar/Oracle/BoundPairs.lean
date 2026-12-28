module

import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.Induction
import Hstar.Oracle.Certificates

/-! # Binding a bound and its largest failure test with A -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion

open Hstar.ClosedLambda
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)

/-- A callback receives a test and the input on which it vanishes. -/
def boundStep : Behavior :=
  lam2 (cst (Algebra.denote .pair) ⋆ v1 ⋆ (v0 ⋆ cst ⊥))

def boundPairs : Term := .app .aConstructor (termOf boundStep)

private theorem pair_beta (a b f : Completion) :
    app (pair a b) f = app (app f a) b := by
  unfold pair
  approximate_completion
  exact Behavior.pair_apply _ _ _

theorem boundStep_apply (r s : Completion) :
    app (pair r s) (embed boundStep) = pair r (app s BOT) := by
  rw [pair_beta]
  unfold pair
  approximate_completion
  unfold boundStep
  beta

/-- The exact graph of the antitone operation is available under a shared binder. -/
theorem boundPairs_eq :
    embed (Algebra.denote boundPairs) = ⨆ x : Completion, pair (annihilator x) x := by
  change embed (Behavior.app (Algebra.denote .aConstructor) (Algebra.denote (termOf boundStep))) = _
  rw [denote_termOf, ← app_embed, aConstructor_eq_sSup_completedPairs, sSup_eq_iSup]
  simp only [iSup_app_left]
  apply le_antisymm
  · refine iSup_le ?_
    intro p
    refine iSup_le ?_
    rintro ⟨r, s, h, rfl⟩
    rw [boundStep_apply]
    refine le_iSup_of_le (app s BOT) (app_mono (app_mono le_rfl
      (le_annihilator_iff.mpr ?_)) le_rfl)
    rw [← comp_apply]
    exact le_antisymm ((app_mono h le_rfl).trans_eq (identity_apply _)) (embed_bot_le _)
  · refine iSup_le fun x => ?_
    have he : comp (annihilator x) (app K x) ≤ I := by
      apply le_of_app_le
      intro y
      rw [comp_apply, k_apply, annihilator_apply_of_le le_rfl]
      exact embed_bot_le _
    refine le_iSup_of_le (pair (annihilator x) (app K x)) (le_iSup_of_le ⟨_, _, he, rfl⟩ ?_)
    rw [boundStep_apply, k_apply]

theorem boundPairs_apply (f : Completion) :
    app (embed (Algebra.denote boundPairs)) f =
      ⨆ x : Completion, app (app f (annihilator x)) x := by
  simp only [boundPairs_eq, iSup_app_left, pair_beta]

/-- A universal bound can be checked at all vanishing pairs, or just maximal ones. -/
theorem boundPairs_le_iff (f z : Completion) :
    app (embed (Algebra.denote boundPairs)) f ≤ z ↔
      ∀ h x, app h x = BOT → app (app f h) x ≤ z := by
  rw [boundPairs_apply, iSup_le_iff]
  exact ⟨fun a h x hx => (app_mono (app_mono le_rfl (le_annihilator_iff.mpr hx))
    le_rfl).trans (a x), fun a x => a _ x (annihilator_apply_of_le le_rfl)⟩

/-- A callback that produces negative names computes a negative name for
the full intersection. Only the action on maximal pairs needs checking. -/
theorem boundPairs_inf (f : Completion) (g : Completion → Completion)
    (h : ∀ x, app (app f (annihilator x)) x = annihilator (g x)) :
    app (embed (Algebra.denote boundPairs)) f = annihilator (⨅ x, g x) := by
  rw [boundPairs_apply]
  simp only [h]
  apply le_antisymm
  · exact iSup_le fun x => annihilator_le_iff.mpr (iInf_le g x)
  apply le_of_app_le
  intro y
  rw [iSup_app_left]
  by_cases hy : y ≤ ⨅ x, g x
  · rw [annihilator_apply_of_le hy]
    exact embed_bot_le _
  · rw [le_iInf_iff] at hy
    obtain ⟨x, hx⟩ := not_forall.mp hy
    exact (le_embed_top _).trans (le_iSup_of_le x (annihilator_apply_of_not_le hx).ge)

/-- The universal order condition needs no additivity. -/
def orderStep : Behavior := lam4 (v2 ⋆ (v3 ⋆ v1 ⋆ v0))

private theorem order_beta (t h x y : Completion) :
    app (app (app (app (embed orderStep) t) h) x) y = app h (app (app t x) y) := by
  approximate_completion
  unfold orderStep
  beta

theorem boundPairs_order (t y : Completion) :
    app (app (embed (Algebra.denote boundPairs)) (app (embed orderStep) t)) y = BOT ↔
      ∀ x, app (app t x) y ≤ x := by
  rw [boundPairs_apply, iSup_app_left]
  simp only [order_beta]
  constructor
  · intro h x
    exact annihilator_apply_eq_bot.mp
      (le_antisymm ((le_iSup _ x).trans_eq h) (embed_bot_le _))
  · intro h
    exact le_antisymm (iSup_le fun x => (annihilator_apply_of_le (h x)).le) (embed_bot_le _)

/-- Additivity in the tested input gives an intersection of right adjoints. -/
theorem boundPairs_residual (t : Completion) (h : ∀ x, Additive (app t x)) :
    app (embed (Algebra.denote boundPairs)) (app (embed orderStep) t) =
      annihilator (⨅ x, ruleStep Set.univ (app t x) x) := by
  apply boundPairs_inf
  intro x
  rw [← (h x).pullback]
  apply ext_app
  intro y
  rw [order_beta, comp_apply]

/-- Test the action of an endomorphism on the bound. -/
def diagonalStep : Behavior := lam3 (v2 ⋆ (v0 ⋆ v1))

private theorem diagonal_beta (h x f : Completion) :
    app (app (app (embed diagonalStep) h) x) f = app h (app f x) := by
  approximate_completion
  unfold diagonalStep
  beta

/-- A finite term for the largest test vanishing on the identity. -/
theorem boundPairs_diagonal :
    embed (Algebra.denote (.app boundPairs (termOf diagonalStep))) = annihilator I := by
  change embed (Behavior.app _ (Algebra.denote (termOf diagonalStep))) = _
  rw [denote_termOf, ← app_embed, boundPairs_apply]
  apply ext_app
  intro f
  simp only [iSup_app_left, diagonal_beta]
  by_cases hf : f ≤ I
  · rw [annihilator_apply_of_le hf]
    apply le_antisymm _ (embed_bot_le _)
    exact iSup_le fun x => (annihilator_apply_of_le
      ((app_mono hf le_rfl).trans_eq (identity_apply x))).le
  · rw [annihilator_apply_of_not_le hf]
    obtain ⟨x, hx⟩ : ∃ x, ¬ app f x ≤ x := by
      by_contra! h
      exact hf (le_of_app_le fun y => (h y).trans_eq (identity_apply y).symm)
    exact le_antisymm (le_embed_top _) (le_iSup_of_le x (annihilator_apply_of_not_le hx).ge)

/-- The joint binder cannot be replaced by an unrestricted unary projection. -/
theorem no_annihilator_program : ¬ ∃ f, ∀ x, app f x = annihilator x := by
  rintro ⟨f, h⟩
  have he := app_mono (le_refl f) (embed_bot_le TOP)
  rw [h, h, annihilator_le_iff, embed_le_iff] at he
  exact Behavior.bot_ne_top (le_antisymm _root_.bot_le he)

end Hstar.Observation.Completion
