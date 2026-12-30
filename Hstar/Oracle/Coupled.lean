module

import Mathlib.Order.CompleteLattice.Basic
public import Hstar.ClosedLambda
import Hstar.A.Basis
import Hstar.Oracle.CompletedLimits
public import Hstar.A.CompletedPairs
import Hstar.Oracle.CompletedOrder

/-! # Suprema of exact retractions and disjoint tests -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda
open ASimpleIdentity (retract idSec)

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)

theorem A_eq_exact :
    A = sSup {p | ∃ r s : Completion, comp r s = I ∧ p = pair r s} := by
  apply le_antisymm
  · rw [Behavior.A_eq_iSup_widthPair]
    refine iSup_le fun n => le_sSup ?_
    refine ⟨embed (retract Behavior.aConstructor n), embed (idSec n), ?_, ?_⟩
    · rw [comp, app_embed, app_embed]
      exact congrArg embed (Behavior.widthPair_exact n)
    · rw [pair, app_embed, app_embed]
      rfl
  · rw [A_eq_sSup_completedPairs]
    apply sSup_le
    rintro _ ⟨r, s, h, rfl⟩
    exact le_sSup ⟨r, s, h.le, rfl⟩

theorem iSup_app_embed {ι : Sort*} (f : ι → Completion) (x : Behavior) :
    app (⨆ i, f i) (embed x) = ⨆ i, app (f i) (embed x) := by
  refine le_antisymm ?_ (iSup_le fun i => app_mono (le_iSup f i) le_rfl)
  rw [app_left]
  refine iSup_le fun b => ?_
  intro args ha
  obtain ⟨t, ht⟩ := Quotient.exists_rep x
  have hx : Behavior.ofCode t = x := ht
  rw [mem_embed, ← hx, Behavior.mem_traces_app] at ha
  obtain ⟨i, hi⟩ := (mem_iSup _ _).mp (b.property ha)
  obtain ⟨g, hg, h⟩ := (f i).covered hi
  rw [← hx]
  exact (mem_iSup _ _).mpr ⟨i, embed_app_le h le_rfl
    ((Behavior.mem_traces_app _ _ _).mpr hg)⟩

/-- The callback for disjoint tests, applied to an admissible pair. -/
def disjointStep : Behavior :=
  lam2 (cst (Algebra.denote .pair) ⋆ (cst (Algebra.denote .k) ⋆ v1) ⋆
    (cst (Algebra.denote .k) ⋆ (v0 ⋆ cst ⊥)))

theorem disjointStep_apply (r s : Completion) :
    app (pair r s) (embed disjointStep) = pair (app K r) (app K (app s BOT)) := by
  unfold pair
  approximate_completion
  rw [show ∀ x y : Behavior, Behavior.app (Behavior.app (Behavior.app
    (Algebra.denote .pair) x) y) disjointStep =
      Behavior.app (Behavior.app disjointStep x) y from fun x y => Behavior.pair_apply _ _ _]
  unfold disjointStep
  beta

def disjointTerm : Term := .app .aConstructor (termOf disjointStep)

/-- Disjointness is checked at TOP. Constant functions dominate the two
fields, and admissibility at BOT supplies exactly the needed test. -/
theorem disjointTerm_eq :
    embed (Algebra.denote disjointTerm) =
      sSup {z | ∃ p q : Completion, app (app S p) q = BOT ∧ z = pair p q} := by
  change embed (Behavior.app (Algebra.denote .aConstructor) (Algebra.denote (termOf disjointStep))) = _
  rw [denote_termOf, ← app_embed, aConstructor_eq_A]
  apply le_antisymm
  · rw [Behavior.A_eq_iSup_widthPair, iSup_app_embed]
    refine iSup_le fun n => ?_
    let r := embed (retract Behavior.aConstructor n)
    let s := embed (idSec n)
    have he : comp r s = I := by
      rw [comp, app_embed, app_embed]
      exact congrArg embed (Behavior.widthPair_exact n)
    have hp : embed (Behavior.widthPair n) = pair r s := by
      rw [pair, app_embed, app_embed]
      rfl
    rw [hp, disjointStep_apply]
    refine le_sSup ⟨_, _, ?_, rfl⟩
    apply ext_app
    intro x
    rw [subs_apply, k_apply, k_apply, ← comp_apply, he, identity_apply, bot_apply]
  · apply sSup_le
    rintro _ ⟨p, q, h, rfl⟩
    let r := app p TOP
    let s := app K (app q TOP)
    have hadm : comp r s ≤ I := by
      apply le_of_app_le
      intro x
      have hb := congrArg (app · TOP) h
      rw [subs_apply, bot_apply] at hb
      unfold r s
      rw [comp_apply, k_apply, hb]
      exact embed_bot_le _
    have hp : pair r s ≤ A := by
      rw [A_eq_sSup_completedPairs]
      exact le_sSup ⟨r, s, hadm, rfl⟩
    refine le_trans ?_ (app_mono hp (le_refl (embed disjointStep)))
    rw [disjointStep_apply]
    have bound (f : Completion) : f ≤ app K (app f TOP) := by
      apply le_of_app_le
      intro x
      rw [k_apply]
      exact app_mono le_rfl (le_embed_top _)
    unfold s
    rw [k_apply]
    exact app_mono (app_mono le_rfl (bound p)) (bound q)

end Hstar.Observation.Completion
