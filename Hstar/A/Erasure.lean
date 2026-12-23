module

public import Hstar.A.Basis
public import Hstar.ClosedLambda
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.CompletedApplication

/-! # Argument erasure gates for canonical A pairs

The operator `erase n` replaces the first `n` arguments of a function by `⊥`.
On the canonical exact pair of positive width `w`, `retract A w (erase n (idSec w x))`
recovers `x` when `n ≤ w` and collapses to `⊥` when `w < n`.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Behavior

open ClosedLambda
open ASimpleIdentity (retract idSec pSec payload decode_le pSec_payload pSec_bot)

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

/-- Step advancing argument erasure by one position: `next d z = K (d (z ⊥))`. -/
def eraseNext : Behavior :=
  lam2 (cst K ⋆ (v1 ⋆ (v0 ⋆ cst ⊥)))

theorem eraseNext_apply (d z : Behavior) :
    app (app eraseNext d) z = app K (app d (app z ⊥)) := by
  unfold eraseNext
  beta

/-- Erase the first `n` arguments of a behavior by replacing them with `⊥`. -/
def erase : Nat → Behavior
  | 0 => I
  | n + 1 => app eraseNext (erase n)

theorem erase_zero : erase 0 = I := rfl

theorem erase_succ (n : Nat) : erase (n + 1) = app eraseNext (erase n) := rfl

theorem erase_succ_apply (n : Nat) (z : Behavior) :
    app (erase (n + 1)) z = app K (app (erase n) (app z ⊥)) :=
  eraseNext_apply (erase n) z

theorem eraseNext_le_identity {d : Behavior} (hd : d ≤ I) : app eraseNext d ≤ I := by
  apply le_of_app_le
  intro z
  apply le_of_app_le
  intro a
  rw [eraseNext_apply, k_apply, identity_apply]
  exact ((app_mono hd le_rfl).trans_eq (identity_apply _)).trans
    (app_mono le_rfl _root_.bot_le)

theorem erase_le_identity (n : Nat) : erase n ≤ I := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact eraseNext_le_identity ih

theorem erase_applyList (n : Nat) (z : Behavior) {xs : List Behavior} (h : xs.length = n) :
    applyList (app (erase n) z) xs = applyList z (List.replicate n ⊥) := by
  induction n generalizing z xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp h]
    exact identity_apply z
  | succ n ih =>
    cases xs with
    | nil => cases h
    | cons a ys =>
      rw [applyList, erase_succ_apply, k_apply, ih (app z ⊥) (Nat.succ.inj h),
        List.replicate_succ, applyList]

theorem k_bot_eq_bot : app K (⊥ : Behavior) = ⊥ := by
  apply le_bot_iff.mp
  apply le_of_app_le
  intro a
  rw [k_apply, bot_apply]

theorem erase_eq_bot_of_applyList_bot {n : Nat} {z : Behavior}
    (h : applyList z (List.replicate n ⊥) = ⊥) : app (erase n) z = ⊥ := by
  induction n generalizing z with
  | zero => exact (identity_apply z).trans h
  | succ n ih =>
    rw [erase_succ_apply]
    have h' : applyList (app z ⊥) (List.replicate n ⊥) = ⊥ := by
      simpa only [List.replicate_succ, applyList] using h
    rw [ih h', k_bot_eq_bot]

theorem erase_idSec_eq_bot {w n : Nat} (hw : 0 < w) (hn : w < n) (x : Behavior) :
    app (erase n) (app (idSec w) x) = ⊥ := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  apply erase_eq_bot_of_applyList_bot
  exact pSec_bot (n := w' + 1) x (by simp [hn])

theorem retract_strict {r s : Behavior} (h : Algebra.Admissible r s) : app r ⊥ = ⊥ :=
  le_bot_iff.mp ((app_mono le_rfl _root_.bot_le).trans ((Algebra.admissible_iff r s).mp h ⊥))

theorem retract_erase_idSec_eq {w n : Nat} (hw : 0 < w) (hn : n ≤ w) (x : Behavior) :
    app (retract aConstructor w) (app (erase n) (app (idSec w) x)) = x := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  apply le_antisymm
  · have he := app_mono (erase_le_identity n) (le_refl (app (idSec (w' + 1)) x))
    rw [identity_apply] at he
    exact (app_mono le_rfl he).trans ((Algebra.admissible_iff _ _).mp (widthPair_admissible _) x)
  · refine le_trans ?_ (decode_le (w' + 1) (app (erase n) (app (idSec (w' + 1)) x)))
    have hsplit : List.replicate (w' + 1) TOP =
        List.replicate n TOP ++ List.replicate (w' + 1 - n) TOP := by
      rw [List.replicate_append_replicate, Nat.add_sub_of_le hn]
    rw [hsplit, List.append_assoc, applyList_append,
      erase_applyList n (app (idSec (w' + 1)) x) (List.length_replicate ..),
      ← applyList_append, ← List.append_assoc]
    have hpay : x = applyList (app (pSec (w' + 1)) x)
        ((List.replicate n ⊥ ++ List.replicate (w' + 1 - n) TOP) ++ payload (w' + 1)) :=
      (pSec_payload x (by simp; omega)).symm
    exact hpay.le

theorem retract_erase_idSec_eq_bot {w n : Nat} (hw : 0 < w) (hn : w < n) (x : Behavior) :
    app (retract aConstructor w) (app (erase n) (app (idSec w) x)) = ⊥ := by
  rw [erase_idSec_eq_bot hw hn x]
  exact retract_strict (widthPair_admissible w)

/-- Width-`n` callback gate: `eraseGate n x r s = r (erase n (s x))`. -/
def eraseGate (n : Nat) : Behavior :=
  lam3 (v1 ⋆ (cst (erase n) ⋆ (v0 ⋆ v2)))

theorem eraseGate_apply (n : Nat) (x r s : Behavior) :
    app (app (app (eraseGate n) x) r) s = app r (app (erase n) (app s x)) := by
  unfold eraseGate
  beta

theorem widthPair_eraseGate {w n : Nat} (hw : 0 < w) (x : Behavior) :
    app (widthPair w) (app (eraseGate n) x) = if n ≤ w then x else ⊥ := by
  rw [widthPair, pair_apply, eraseGate_apply]
  split_ifs with h
  · exact retract_erase_idSec_eq hw h x
  · exact retract_erase_idSec_eq_bot hw (Nat.lt_of_not_ge h) x

theorem aConstructor_eraseGate (n : Nat) (x : Behavior) :
    app aConstructor (app (eraseGate n) x) = x := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s h
    change app (app (app (eraseGate n) x) r) s ≤ x
    rw [eraseGate_apply]
    have he := app_mono (erase_le_identity n) (le_refl (app s x))
    rw [identity_apply] at he
    exact (app_mono le_rfl he).trans ((Algebra.admissible_iff r s).mp h x)
  · have hw : 0 < n + 1 := Nat.succ_pos n
    have hle := app_mono (widthPair_le (n + 1)) (le_refl (app (eraseGate n) x))
    rw [widthPair_eraseGate hw x, ite_eq_left (Nat.le_succ n)] at hle
    exact hle

end Hstar.Observation.Behavior

namespace Hstar.Observation.Completion

open Behavior (widthPair aConstructor eraseGate widthPair_eraseGate aConstructor_eraseGate)

theorem widthPair_eraseGate_completed {w n : Nat} (hw : 0 < w) (x : Completion) :
    app (embed (widthPair w)) (app (embed (eraseGate n)) x) = if n ≤ w then x else ⊥ := by
  split_ifs with h
  · approximate_completion
    rw [widthPair_eraseGate hw, ite_eq_left h]
  · have hbot : (⊥ : Completion) = embed (⊥ : Behavior) :=
      le_antisymm _root_.bot_le (embed_bot_le _)
    rw [hbot]
    approximate_completion
    rw [widthPair_eraseGate hw, ite_eq_right h]

theorem aConstructor_eraseGate_completed (n : Nat) (x : Completion) :
    app (embed aConstructor) (app (embed (eraseGate n)) x) = x := by
  approximate_completion
  exact aConstructor_eraseGate n _

end Hstar.Observation.Completion
