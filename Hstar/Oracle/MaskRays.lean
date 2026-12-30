module

import Hstar.Oracle.MaskCenter
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.MaskInterval
import Hstar.Oracle.MaskShift

/-! # All earlier and later slots by closure
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace MaskStream
open DataTerms

open Samples.Deflation
local notation "U" => name Set.univ
local notation "R" => value putR
local notation "T" => value readR
local notation "V" => embed (Algebra.denote Term.closure)

def ray (f p : Completion) := app (app V f) (app f p)

theorem ray_succ {f p : Completion} {a b : ℕ}
    (h : atom b ≤ app f (atom a)) (u : atom a ≤ ray f p) : atom b ≤ ray f p :=
  h.trans ((app_mono le_rfl u).trans (map_closure_le _ _))

theorem ray_after {s : Set ℕ} {a b : ℕ} (h : a ∈ s) (u : a < b) :
    atom b ≤ ray R (region s) := by
  induction b, u using Nat.le_induction with
  | base =>
    rw [atom_succ]
    exact (app_mono le_rfl ((atom_mem s a).mpr h)).trans (le_closure _ _)
  | succ i _ ih => exact ray_succ (atom_succ i).le ih

theorem ray_before {s : Set ℕ} {a b : ℕ} (h : a ∈ s) (u : b < a) :
    atom b ≤ ray T (region s) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le u
  induction k generalizing b with
  | zero =>
    rw [Nat.add_zero] at e
    rw [e] at h
    exact (tail_atom b).ge.trans ((app_mono le_rfl ((atom_mem s _).mpr h)).trans (le_closure _ _))
  | succ k ih =>
    apply ray_succ (tail_atom b).ge
    apply ih <;> omega

def different (s : Set ℕ) := {n | ∃ k ∈ s, k ≠ n}
def others (p : Completion) := floor ⊔ (ray R p ⊔ ray T p)

theorem others_at (s : Set ℕ) : others (region s) = region (different s) := by
  apply le_antisymm
  · apply sup_le le_sup_left
    apply sup_le
    · let u := {i | ∃ k ∈ s, k < i}
      refine le_trans ?_ (region_order.mpr (show u ⊆ different s from ?_))
      · apply closure_le
        · refine le_sup_right.trans ((shift_region s).le.trans (region_order.mpr ?_))
          rintro _ ⟨i,hi,rfl⟩
          exact ⟨i,hi,Nat.lt_succ_self _⟩
        refine le_sup_right.trans ((shift_region u).le.trans (region_order.mpr ?_))
        rintro _ ⟨i,⟨j,hj,h⟩,rfl⟩
        exact ⟨j,hj,Nat.lt_succ_of_lt h⟩
      rintro i ⟨j,hj,h⟩
      exact ⟨j,hj,h.ne⟩
    let u := {i | ∃ k ∈ s, i < k}
    refine le_trans ?_ (region_order.mpr (show u ⊆ different s from ?_))
    · apply closure_le
      · refine le_sup_right.trans ((tail_region s).le.trans (region_order.mpr ?_))
        exact fun i h => ⟨i+1,h,Nat.lt_succ_self _⟩
      refine le_sup_right.trans ((tail_region u).le.trans (region_order.mpr ?_))
      rintro i ⟨j,hj,h⟩
      exact ⟨j,hj,Nat.lt_of_succ_lt h⟩
    rintro i ⟨j,hj,h⟩
    exact ⟨j,hj,h.ne'⟩
  apply sup_le le_sup_left
  rw [by_coordinates]
  refine le_trans ?_ le_sup_right
  apply iSup_le
  rintro ⟨i,k,hk,h⟩
  rcases Nat.lt_or_gt_of_ne h with u|u
  · exact le_trans (ray_after hk u) le_sup_left
  exact le_trans (ray_before hk u) le_sup_right

end MaskStream

end Hstar.Observation.Completion
