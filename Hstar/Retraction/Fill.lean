module

public import Hstar.Retraction.Tree
import Mathlib.Order.BoundedOrder.Lattice
import Hstar.Semi

/-! # Fill the part of a tree strictly before each mark

Use the left subtree, root, right subtree order. Any right mark sets
the root. Either a root or a right mark fills the left subtree.
An invalid mark anywhere raises TOP.
-/

@[expose] public noncomputable section

namespace Hstar.Retraction

open Observation (Behavior)
open Observation.Behavior ClosedLambda

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "J" => (Algebra.denote Term.j : Behavior)
local notation "R" => app K I

def Safe (x : Behavior) := app search x ≤ I

theorem safe_full : Safe full := search_full.le

theorem Safe.split {x : Behavior} (h : Safe x) :
    signal x ≤ I ∧ Safe (left x) ∧ Safe (right x) := by
  rw [Safe, search_apply, sup_le_iff] at h
  exact ⟨h.1, h.2, le_sup_right.trans h.1⟩

theorem safe_node {b l r : Behavior} (hb : b ≤ I) (hl : Safe l) (hr : Safe r) :
    Safe (node b l r) := by
  rw [Safe, search_node]
  exact sup_le (sup_le ((app_mono le_rfl hb).trans_eq semiCandidate_identity) hr) hl

theorem safe_iff (x : Behavior) : Safe x ↔ app (app search x) ⊥ = ⊥ := by
  constructor
  · exact fun h => le_bot_iff.mp ((app_mono h le_rfl).trans_eq (Behavior.identity_apply _))
  · intro h
    rcases search_range x with e | e | e
    · exact e.trans_le _root_.bot_le
    · exact e.le
    · simp [e, top_apply] at h

theorem signal_cases {x : Behavior} (h : Safe x) : signal x = ⊥ ∨ signal x = I := by
  by_cases hi : I ≤ signal x
  · exact .inr (le_antisymm h.split.1 hi)
  left
  have hm : mark x = ⊥ := by
    rcases semiCandidate_range (bit x) with e | e | e
    · exact e
    · exact (hi (e.ge.trans le_sup_left)).elim
    · exact (hi ((_root_.le_top.trans e.ge).trans le_sup_left)).elim
  rw [signal, hm, bot_sup_eq]
  rcases search_range (right x) with e | e | e
  · exact e
  · exact (hi (e.ge.trans le_sup_right)).elim
  · exact (hi ((_root_.le_top.trans e.ge).trans le_sup_right)).elim

def step := lam2 (
  let l := v0 ⋆ cst R ⋆ cst K
  let r := v0 ⋆ cst R ⋆ cst R
  let t := cst search ⋆ r
  let s := cst J ⋆ (cst semiCandidate ⋆ (v0 ⋆ cst K)) ⋆ t
  let pair := cst (Algebra.denote .pair)
  cst J ⋆ (cst search ⋆ v0 ⋆ cst ⊥) ⋆
    (pair ⋆ t ⋆ (pair ⋆ (cst J ⋆ (s ⋆ cst full) ⋆ (v1 ⋆ l)) ⋆ (v1 ⋆ r))))

def fill := fixed step

theorem step_apply (t x : Behavior) :
    app (app step t) x = app (app search x) ⊥ ⊔
      node (app search (right x)) (app (signal x) full ⊔ app t (left x)) (app t (right x)) := by
  unfold step
  beta

theorem step_safe (t : Behavior) {x : Behavior} (h : Safe x) :
    app (app step t) x =
      node (app search (right x)) (app (signal x) full ⊔ app t (left x)) (app t (right x)) := by
  rw [step_apply, (safe_iff _).mp h, bot_sup_eq]

theorem fill_safe {x : Behavior} (h : Safe x) :
    app fill x =
      node (app search (right x)) (app (signal x) full ⊔ app fill (left x)) (app fill (right x)) := by
  conv_lhs => rw [fill, fixed_unfold]
  exact step_safe _ h

theorem fill_error {x : Behavior} (h : ¬ Safe x) : app fill x = TOP := by
  have ht : app search x = TOP := by
    rcases search_range x with e | e | e
    · exact (h (e.trans_le _root_.bot_le)).elim
    · exact (h e.le).elim
    · exact e
  rw [fill, fixed_unfold, step_apply, ht, top_apply, top_sup_eq]

theorem fill_le_full {x : Behavior} (h : Safe x) : app fill x ≤ full := by
  apply (fixed_app_le_iff_unfold _ _ _).mpr
  intro n
  induction n generalizing x with
  | zero => exact (bot_apply _).trans_le _root_.bot_le
  | succ n ih =>
    rw [unfold, step_safe _ h]
    exact (node_mono h.split.2.2 (sup_le ((app_mono h.split.1 le_rfl).trans_eq
      (Behavior.identity_apply _)) (ih h.split.2.1)) (ih h.split.2.2)).trans_eq full_eq.symm

theorem fill_full : app fill full = full := by
  apply le_antisymm (fill_le_full safe_full)
  apply fixed_le
  have he : app grow (app fill full) = node I (app fill full) (app fill full) := by
    unfold grow
    beta
  rw [he]
  conv_rhs => rw [fill_safe safe_full]
  have hr : right full = full := by conv_lhs => rw [full_eq, right_node]
  rw [hr, search_full, signal, hr, search_full]
  exact node_mono le_rfl ((fill_le_full safe_full).trans
    ((Behavior.identity_apply full).ge.trans ((app_mono le_sup_right le_rfl).trans le_sup_left))) le_rfl

end Hstar.Retraction
