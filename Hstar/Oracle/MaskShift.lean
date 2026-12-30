module

public import Hstar.Oracle.MaskInterval
import Hstar.Oracle.MaskCenter
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Shifting in the Boolean center
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
namespace MaskStream
open DataTerms

open Samples.Deflation
local notation "U" => name Set.univ
local notation "R" => value putR
local notation "T" => value readR
local notation "V" => embed (Algebra.denote Term.closure)

variable {p : Completion}

theorem tail_sup {ι : Type} (g : ι → Completion) :
    app T (⨆ i, g i) = ⨆ i, app T (g i) := by
  apply ext_app
  intro x
  simp only [readR_at,iSup_app_left]

theorem tail_zero : app T (atom 0) = BOT := right_other (le_refl I)

theorem tail_atom (i : ℕ) : app T (atom (i+1)) = atom i := by
  rw [atom_succ,right]

theorem tail_upper (d : p ≤ U) : app T p ≤ U := by
  refine (app_mono le_rfl d).trans ?_
  conv_lhs => rw [by_coordinates,tail_sup]
  apply iSup_le
  rintro ⟨i,_⟩
  change app T (atom i) ≤ U
  cases i with
  | zero => rw [tail_zero]; exact embed_bot_le _
  | succ n => rw [tail_atom]; exact atom_top _

theorem shift_upper (d : p ≤ U) : app R p ≤ U := by
  refine (app_mono le_rfl d).trans ?_
  conv_lhs => rw [by_coordinates,putR_sup]
  exact iSup_le fun i => (atom_succ i.val).ge.trans (atom_top _)

theorem shift_seen (d : p ≤ U) (i : ℕ) : i ∈ seen (app R p) ↔ ∃ k ∈ seen p, k+1 = i := by
  change ¬ app R p ≤ gap i ↔ _
  have c := (shift_upper d).trans (name_le _)
  cases i with
  | zero =>
    rw [gap,miss_iff prime_bot c]
    have b : app (app R p) I ≤ BOT := by
      apply le_of_app_le
      intro x
      apply le_of_app_le
      intro y
      rw [putR_at,identity_apply,bot_apply,strict (d.trans (name_le _))]
      exact embed_bot_le _
    exact iff_of_false (fun e => e b) (by simp)
  | succ i =>
    rw [gap_succ c,right]
    exact ⟨fun h => ⟨i,h,rfl⟩,by rintro ⟨k,h,v⟩; exact (Nat.succ.inj v) ▸ h⟩

theorem tail_seen (d : p ≤ U) (i : ℕ) : i ∈ seen (app T p) ↔ i+1 ∈ seen p :=
  not_congr (gap_succ (d.trans (name_le _)) i).symm

theorem shift_floor : app R floor ≤ floor := by
  apply le_trans _ region_empty.le
  apply (region_iff (shift_upper floor_top)).mpr
  intro i h
  obtain ⟨k,v,_⟩ := (shift_seen floor_top i).mp h
  exact v (floor_gap k)

theorem tail_floor : app T floor ≤ floor := by
  apply le_trans _ region_empty.le
  apply (region_iff (tail_upper floor_top)).mpr
  exact fun i h => ((tail_seen floor_top i).mp h) (floor_gap _)

theorem shift_region (s : Set ℕ) :
    floor ⊔ app R (region s) = region (Nat.succ '' s) := by
  apply le_antisymm
  · refine sup_le le_sup_left ((region_iff (shift_upper (region_top s))).mpr ?_)
    intro i hi
    rw [shift_seen (region_top s),seen_region] at hi
    exact hi
  refine sup_le le_sup_left ?_
  rw [by_coordinates]
  apply iSup_le
  rintro ⟨_,k,h,rfl⟩
  exact le_trans (atom_succ k).le (le_trans (app_mono le_rfl ((atom_mem s k).mpr h)) le_sup_right)

theorem tail_region (s : Set ℕ) :
    floor ⊔ app T (region s) = region (Nat.succ ⁻¹' s) := by
  apply le_antisymm
  · refine sup_le le_sup_left ((region_iff (tail_upper (region_top s))).mpr ?_)
    intro i hi
    rw [tail_seen (region_top s),seen_region] at hi
    exact hi
  refine sup_le le_sup_left ?_
  rw [by_coordinates]
  apply iSup_le
  rintro ⟨k,h⟩
  exact (tail_atom k).ge.trans ((app_mono le_rfl ((atom_mem s _).mpr h)).trans le_sup_right)

end MaskStream

end Hstar.Observation.Completion
