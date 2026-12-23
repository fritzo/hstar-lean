module

public import Hstar.ClosedLambda
import Hstar.AdjointPairs
import Mathlib.Order.BoundedOrder.Lattice
public import Hstar.Semi.Candidate
import Hstar.Semi

/-! # Testing a binary tree of marks

Read any behavior as a binary tree by Church projections. Search joins
the marks of all nodes after rounding each mark to bottom, identity or
TOP. The full tree stores identity at every node.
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

def node (b l r : Behavior) := Algebra.pair b (Algebra.pair l r)
def bit (x : Behavior) := app x K
def left (x : Behavior) := app (app x R) K
def right (x : Behavior) := app (app x R) R

theorem node_mono {a b l m r s : Behavior} (hb : a ≤ b) (hl : l ≤ m) (hr : r ≤ s) :
    node a l r ≤ node b m s := pair_mono hb (pair_mono hl hr)

theorem bit_node (b l r : Behavior) : bit (node b l r) = b := by
  rw [bit, node, Behavior.pair_apply, k_apply]

theorem left_node (b l r : Behavior) : left (node b l r) = l := by
  rw [left, node, Behavior.pair_apply, k_apply, Behavior.identity_apply, Behavior.pair_apply, k_apply]

theorem right_node (b l r : Behavior) : right (node b l r) = r := by
  rw [right, node, Behavior.pair_apply, k_apply, Behavior.identity_apply, Behavior.pair_apply,
    k_apply, Behavior.identity_apply]

def grow := lam1 (cst (Algebra.denote .pair) ⋆ cst I ⋆ (cst (Algebra.denote .pair) ⋆ v0 ⋆ v0))

def full := fixed grow

theorem full_eq : full = node I full full := by
  conv_lhs => rw [full, fixed_unfold]
  unfold grow
  beta

def mark (x : Behavior) := app semiCandidate (bit x)

def searchStep := lam2 (cst J ⋆ (cst J ⋆ (cst semiCandidate ⋆ (v0 ⋆ cst K))
  ⋆ (v1 ⋆ (v0 ⋆ cst R ⋆ cst R))) ⋆ (v1 ⋆ (v0 ⋆ cst R ⋆ cst K)))

def search := fixed searchStep

theorem searchStep_apply (t x : Behavior) :
    app (app searchStep t) x = mark x ⊔ app t (right x) ⊔ app t (left x) := by
  unfold searchStep
  beta

def signal (x : Behavior) := mark x ⊔ app search (right x)

theorem search_apply (x : Behavior) :
    app search x = signal x ⊔ app search (left x) := by
  conv_lhs => rw [search, fixed_unfold]
  exact searchStep_apply _ _

theorem search_node (b l r : Behavior) :
    app search (node b l r) = app semiCandidate b ⊔ app search r ⊔ app search l := by
  rw [search_apply, signal, mark, bit_node, left_node, right_node]

theorem search_full : app search full = I := by
  apply le_antisymm
  · apply (fixed_app_le_iff_unfold _ _ _).mpr
    intro n
    induction n with
    | zero => exact (bot_apply _).trans_le _root_.bot_le
    | succ n ih =>
      rw [unfold, searchStep_apply]
      conv_lhs => rw [full_eq, mark, bit_node, left_node, right_node, semiCandidate_identity]
      exact sup_le (sup_le le_rfl ih) ih
  · conv_rhs => rw [full_eq, search_node, semiCandidate_identity]
    exact le_sup_left.trans le_sup_left

theorem search_bot : app search ⊥ = ⊥ := by
  apply le_bot_iff.mp
  apply (fixed_app_le_iff_unfold _ _ _).mpr
  intro n
  induction n with
  | zero => exact (bot_apply _).le
  | succ n ih =>
    simp only [unfold, searchStep_apply, mark, bit, left, right, bot_apply, semiCandidate_bot]
    exact sup_le (sup_le le_rfl ih) ih

theorem search_range (x : Behavior) :
    app search x = ⊥ ∨ app search x = I ∨ app search x = TOP := by
  by_cases h : app search x = TOP
  · exact .inr (.inr h)
  by_cases hi : I ≤ app search x
  · right
    left
    apply le_antisymm _ hi
    apply (fixed_app_le_iff_unfold _ _ _).mpr
    intro n
    clear hi
    induction n generalizing x with
    | zero => exact (bot_apply _).trans_le _root_.bot_le
    | succ n ih =>
      rw [search_apply, signal] at h
      rw [unfold, searchStep_apply]
      refine sup_le (sup_le ?_ (ih _ fun e => h (by rw [e, sup_top_eq, top_sup_eq])))
        (ih _ fun e => h (by rw [e, sup_top_eq]))
      rcases semiCandidate_range (bit x) with e | e | e
      · exact e.trans_le _root_.bot_le
      · exact e.le
      · exact (h (by rw [mark, e, top_sup_eq, top_sup_eq])).elim
  left
  apply le_bot_iff.mp
  apply (fixed_app_le_iff_unfold _ _ _).mpr
  intro n
  clear h
  induction n generalizing x with
  | zero => exact (bot_apply _).le
  | succ n ih =>
    rw [search_apply, signal] at hi
    rw [unfold, searchStep_apply]
    refine sup_le (sup_le ?_ (ih _ fun e => hi (e.trans (le_sup_right.trans le_sup_left))))
      (ih _ fun e => hi (e.trans le_sup_right))
    rcases semiCandidate_range (bit x) with e | e | e
    · exact e.le
    · exact (hi (e.ge.trans (le_sup_left.trans le_sup_left))).elim
    · exact (hi (by rw [mark, e, top_sup_eq, top_sup_eq]; exact _root_.le_top)).elim

theorem search_top : app search TOP = TOP := by
  have ht : app semiCandidate TOP = TOP := _root_.le_top.antisymm (le_closure _ _)
  rw [search_apply, signal, mark, bit, top_apply, ht, top_sup_eq, top_sup_eq]

end Hstar.Retraction
