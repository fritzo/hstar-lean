module

import Hstar.Oracle.KernelPower
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
import Hstar.Oracle.HornFamilies
public import Hstar.Oracle.BoundPairs
import Hstar.Oracle.KernelBinder

/-! # Finite right adjoints of the pair binders -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "B" => embed (Algebra.denote Term.b)
local notation "K" => embed (Algebra.denote Term.k)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "DIV" => embed Behavior.div
local notation "SEMI" => embed Behavior.rawSemi
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "D" => embed (Algebra.denote boundPairs)

def ceiling (t z : Completion) := t ⊔ app K (app K z)

theorem ceiling_iff (t q z : Completion) (ht : ∀ r s,
    app (app t r) s = BOT ∨ app (app t r) s = TOP) :
    q ≤ ceiling t z ↔ ∀ r s, app (app t r) s = BOT → app (app q r) s ≤ z := by
  constructor
  · intro h r s he
    refine (app_mono (app_mono h le_rfl) le_rfl).trans ?_
    rw [ceiling, sup_app, sup_app, k_apply, k_apply, he]
    exact sup_le (embed_bot_le _) le_rfl
  intro h
  apply le_of_app_le
  intro r
  apply le_of_app_le
  intro s
  rw [ceiling, sup_app, sup_app, k_apply, k_apply]
  rcases ht r s with he | he
  · exact (h r s he).trans le_sup_right
  rw [he]
  exact (le_embed_top _).trans le_sup_left

theorem ceiling_bot (t : Completion) : ceiling t BOT = t := by
  apply ext_app
  intro r
  apply ext_app
  intro s
  rw [ceiling, sup_app, sup_app, k_apply, k_apply, sup_eq_left.mpr (embed_bot_le _)]

theorem div_at (r s : Completion) :
    app (app (app B DIV) r) s = app DIV (app r s) := comp_apply _ _ _

theorem bound_residual (q z : Completion) :
    app D q ≤ z ↔ q ≤ ceiling (app B DIV) z := by
  rw [boundPairs_le_iff, ceiling_iff]
  · simp only [div_at, normalize_zero]
  intro r s
  rw [div_at]
  by_cases h : app r s = BOT
  · exact .inl ((normalize_zero _).mpr h)
  exact .inr (nonzero h)

theorem bound_zero (q : Completion) : app D q = BOT ↔ q ≤ app B DIV := by
  rw [← ceiling_bot (app B DIV), ← bound_residual]
  exact ⟨fun h => h.le,fun h => le_antisymm h (embed_bot_le _)⟩

def failure := comp (app B (comp Y SEMI)) B

theorem failure_at (r s : Completion) :
    app (app failure r) s = app (annihilator I) (comp r s) := by
  rw [failure, comp_apply, identity_test]
  exact comp_apply _ _ _

theorem admissible_le (q z : Completion) :
    app A q ≤ z ↔ ∀ r s, comp r s ≤ I → app (app q r) s ≤ z := by
  rw [aConstructor_eq_sSup_completedPairs, sSup_eq_iSup]
  simp only [iSup_app_left, iSup_le_iff]
  constructor
  · intro h r s he
    rw [← Horn.pair_at]
    exact h _ ⟨r,s,he,rfl⟩
  rintro h _ ⟨r,s,he,rfl⟩
  rw [Horn.pair_at]
  exact h r s he

theorem pair_residual (q z : Completion) :
    app A q ≤ z ↔ q ≤ ceiling failure z := by
  rw [admissible_le, ceiling_iff]
  · simp only [failure_at, annihilator_apply_eq_bot]
  intro r s
  rw [failure_at]
  by_cases h : comp r s ≤ I
  · exact .inl (annihilator_apply_of_le h)
  exact .inr (annihilator_apply_of_not_le h)

theorem pair_zero (q : Completion) : app A q = BOT ↔ q ≤ failure := by
  rw [← ceiling_bot failure, ← pair_residual]
  exact ⟨fun h => h.le,fun h => le_antisymm h (embed_bot_le _)⟩

theorem pair_section (z : Completion) : app A (ceiling failure z) = z := by
  refine le_antisymm ((pair_residual _ _).mpr le_rfl) ?_
  have e := (admissible_le _ _).mp (le_refl (app A (ceiling failure z))) BOT BOT
    (le_of_app_le fun x => by rw [comp_apply, bot_apply]; exact embed_bot_le _)
  rw [ceiling, sup_app, sup_app, k_apply, k_apply] at e
  exact le_sup_right.trans e

theorem bound_section (z : Completion) : app D (ceiling (app B DIV) z) = z := by
  refine le_antisymm ((bound_residual _ _).mpr le_rfl) ?_
  have e := (boundPairs_le_iff _ _).mp (le_refl (app D (ceiling (app B DIV) z))) BOT BOT
    (bot_apply _)
  rw [ceiling, sup_app, sup_app, k_apply, k_apply] at e
  exact le_sup_right.trans e

theorem pair_test : comp DIV A = annihilator failure := by
  apply ext_app
  intro q
  rw [comp_apply]
  by_cases h : q ≤ failure
  · rw [annihilator_apply_of_le h, (pair_zero _).mpr h, app_embed, Behavior.div_bot]
  rw [annihilator_apply_of_not_le h, nonzero (mt (pair_zero _).mp h)]


end Hstar.Observation.Completion.Kernel
