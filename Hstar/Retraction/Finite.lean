module

public import Hstar.Retraction.Descent
import Hstar.Retraction.Idempotent
import Mathlib.Order.BoundedOrder.Lattice

/-! # A finite descent for each unfolding

First clear the right subtree, then the root, then the left subtree.
The resulting bound has no marks. The test for a step down the left
subtree also checks that the root and right subtree remain clear.
-/

@[expose] public noncomputable section

namespace Hstar.Retraction

open Observation (Behavior)
open Observation.Behavior ClosedLambda

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "J" => (Algebra.denote Term.j : Behavior)
local notation "R" => app K I

private theorem left_bound {t x : Behavior} (ht : t ≤ fill) (hx : Safe x) :
    app (signal x) full ⊔ app t (left x) ≤ full :=
  sup_le ((app_mono hx.split.1 le_rfl).trans_eq (Behavior.identity_apply _))
    ((app_mono ht le_rfl).trans (fill_le_full hx.split.2.1))

private def testRight (q : Behavior) := lam1 (cst q ⋆ (v0 ⋆ cst R ⋆ cst R))

private theorem testRight_apply (q x : Behavior) :
    app (testRight q) x = app q (right x) := by
  unfold testRight
  beta

private theorem lower_right {t a b : Behavior} (ht : t ≤ fill) (d : Descent t a b) :
    Descent (app step t) (node I full a) (node I full b) := by
  induction d with
  | single ha hle q hq bound =>
    refine .single (safe_node le_rfl safe_full ha) (node_mono le_rfl le_rfl hle) (testRight q) ?_ ?_
    · rw [testRight_apply, right_node, hq]
    intro x hx he
    rw [testRight_apply] at he
    rw [step_safe _ hx]
    exact node_mono hx.split.2.2 (left_bound ht hx) (bound _ hx.split.2.2 he)
  | trans _ _ ih jh => exact .trans ih jh

private def testLeft (q : Behavior) := lam1 (cst J ⋆
  (cst J ⋆ (cst semiCandidate ⋆ (v0 ⋆ cst K)) ⋆ (cst search ⋆ (v0 ⋆ cst R ⋆ cst R)))
  ⋆ (cst q ⋆ (v0 ⋆ cst R ⋆ cst K)))

private theorem testLeft_apply (q x : Behavior) :
    app (testLeft q) x = signal x ⊔ app q (left x) := by
  unfold testLeft
  beta

private theorem lower_left {t a b z : Behavior} (hz : app search z = ⊥)
    (empty : ∀ x, app search x = ⊥ → app t x ≤ z) (d : Descent t a b) :
    Descent (app step t) (node ⊥ a z) (node ⊥ b z) := by
  induction d with
  | single ha hle q hq bound =>
    refine .single (safe_node _root_.bot_le ha (hz.trans_le _root_.bot_le))
      (node_mono le_rfl hle le_rfl) (testLeft q) ?_ ?_
    · rw [testLeft_apply, signal, mark, bit_node, semiCandidate_bot, right_node, hz,
        left_node, hq, sup_idem, sup_idem]
    intro x hx he
    rw [testLeft_apply] at he
    have hs := le_bot_iff.mp (le_sup_left.trans_eq he)
    have hr := off_right hs
    rw [step_safe _ hx, hs, bot_apply, bot_sup_eq]
    exact node_mono hr.le (bound _ hx.split.2.1 (le_bot_iff.mp (le_sup_right.trans_eq he)))
      (empty _ hr)
  | trans _ _ ih jh => exact .trans ih jh

private theorem lower_root {t z : Behavior} (ht : t ≤ fill) (hz : app search z = ⊥)
    (empty : ∀ x, app search x = ⊥ → app t x ≤ z) :
    Descent (app step t) (node I full z) (node ⊥ full z) := by
  refine .single (safe_node le_rfl safe_full (hz.trans_le _root_.bot_le))
    (node_mono _root_.bot_le le_rfl le_rfl) (testRight search) ?_ ?_
  · rw [testRight_apply, right_node, hz]
  intro x hx he
  rw [testRight_apply] at he
  rw [step_safe _ hx]
  exact node_mono he.le (left_bound ht hx) (empty _ he)

theorem unfold_descent (n : Nat) :
    ∃ z, app search z = ⊥ ∧ (∀ x, app search x = ⊥ → app (unfold step n) x ≤ z) ∧
      Descent (unfold step n) full z := by
  induction n with
  | zero =>
    refine ⟨⊥, search_bot, fun x _ => (bot_apply x).le,
      .single safe_full _root_.bot_le ⊥ (bot_apply _) (fun x _ _ => (bot_apply x).le)⟩
  | succ n ih =>
    obtain ⟨z, hz, empty, d⟩ := ih
    have ht : unfold step n ≤ fill := unfold_le_fixed _ _
    refine ⟨node ⊥ z z, ?_, ?_, ?_⟩
    · rw [search_node, hz, semiCandidate_bot, sup_idem, sup_idem]
    · intro x hx
      have hs : Safe x := hx.trans_le _root_.bot_le
      rw [search_apply] at hx
      have e := le_bot_iff.mp (le_sup_left.trans_eq hx)
      rw [unfold, step_safe _ hs, e, bot_apply, bot_sup_eq]
      exact node_mono (off_right e).le (empty _ (le_bot_iff.mp (le_sup_right.trans_eq hx)))
        (empty _ (off_right e))
    · have hr := lower_right ht d
      rw [← full_eq] at hr
      exact hr.trans ((lower_root ht hz empty).trans (lower_left hz empty d))

end Hstar.Retraction
