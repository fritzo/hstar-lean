module

public import Hstar.Oracle.QLessTrees

/-! # Two opposed chains with jointly observable stages -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Cuts

open Hstar.ClosedLambda Hstar.QLess.Trees
open Hstar.PartrecCompiler (num num_succ_apply recC rec_zero rec_succ)
open Hstar.Plotkin (idB id_app idB_ne_bot)
open Behavior (fixed fixed_unfold bot_apply k_apply)

local notation "ap" => Behavior.app

def iterateC (f z : Behavior) : Behavior :=
  ap (ap recC z) (ap (Algebra.denote .k) f)

theorem iterateC_num (f z : Behavior) (n : ℕ) :
    ap (iterateC f z) (num n) = (ap f)^[n] z := by
  unfold iterateC
  induction n with
  | zero => exact rec_zero _ _
  | succ n ih => rw [rec_succ, Behavior.k_apply, ih, Function.iterate_succ_apply']

def push : Behavior := lam3 (v0 ⋆ v2 ⋆ v1)

theorem push_apply (b x i : Behavior) :
    ap (ap (ap push b) x) i = ap (ap i b) x := by unfold push; beta

def lower (n : ℕ) : Behavior := (ap (ap push idB))^[n + 1] ⊥

def upper (n : ℕ) : Behavior := (ap (ap push ⊥))^[n] (fixed (ap push idB))

theorem lower_mono : Monotone lower := by
  apply monotone_nat_of_le_succ
  intro n
  unfold lower
  rw [Function.iterate_succ_apply _ (n + 1)]
  exact (show Monotone (ap (ap push idB)) from fun _ _ h =>
    Behavior.app_mono le_rfl h).iterate _ _root_.bot_le

theorem upper_anti : Antitone upper := by
  apply antitone_nat_of_succ_le
  intro n
  unfold upper
  rw [Function.iterate_succ_apply]
  apply (show Monotone (ap (ap push ⊥)) from fun _ _ h =>
    Behavior.app_mono le_rfl h).iterate
  exact le_trans (Behavior.app_mono (Behavior.app_mono le_rfl _root_.bot_le) le_rfl)
    (fixed_unfold _).ge

theorem lower_num (n i : ℕ) :
    ap (lower n) (num i) = if i ≤ n then idB else ⊥ := by
  unfold lower
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rw [Function.iterate_one, push_apply]; exact k_apply _ _
    | succ i => rw [Function.iterate_one, push_apply, num_succ_apply, bot_apply]; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', push_apply]
    cases i with
    | zero => exact k_apply _ _
    | succ i => simp only [num_succ_apply, ih, Nat.succ_le_succ_iff]

private theorem full_num (i : ℕ) : ap (fixed (ap push idB)) (num i) = idB := by
  induction i with
  | zero => rw [fixed_unfold, push_apply]; exact k_apply _ _
  | succ i ih => rw [fixed_unfold, push_apply, num_succ_apply, ih]

theorem upper_num (n i : ℕ) :
    ap (upper n) (num i) = if n ≤ i then idB else ⊥ := by
  unfold upper
  induction n generalizing i with
  | zero => simp [full_num]
  | succ n ih =>
    rw [Function.iterate_succ_apply', push_apply]
    cases i with
    | zero => exact k_apply _ _
    | succ i => simp only [num_succ_apply, ih, Nat.succ_le_succ_iff]

def atCut : Behavior := lam3 ((v2 ⋆ v0) ⋆ ((v1 ⋆ v0) ⋆ v0))

theorem atCut_apply (n i : ℕ) :
    ap (ap (ap atCut (lower n)) (upper n)) (num i) = if n = i then num i else ⊥ := by
  have h (p q x : Behavior) : ap (ap (ap atCut p) q) x = ap (ap p x) (ap (ap q x) x) := by
    unfold atCut
    beta
  rw [h, lower_num, upper_num]
  split_ifs <;> first | omega | simp [id_app, bot_apply]

def readCut : Behavior := lam2 (cst rows ⋆ (cst atCut ⋆ v1 ⋆ v0))

theorem readCut_apply (n : ℕ) : ap (ap readCut (lower n)) (upper n) = num n := by
  have h (p q : Behavior) : ap (ap readCut p) q = ap rows (ap (ap atCut p) q) := by
    unfold readCut
    beta
  rw [h]
  apply embedding.injective
  change embed _ = embed _
  refine le_antisymm ((embed_rows_le _ _).mpr fun i => ?_) ?_
  · rw [atCut_apply]
    split
    next he => rw [he]
    next => exact embed_bot_le _
  · have hh := (embed_rows_le (ap (ap atCut (lower n)) (upper n)) _).mp le_rfl n
    simpa only [atCut_apply, ite_true] using hh

end Hstar.Observation.Completion.Cuts
