module

public import Hstar.Oracle.MaskSingleton
import Hstar.Oracle.MaskShift
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Finite tests on the Boolean center
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
namespace MaskStream
open DataTerms

open Samples.Deflation
local notation "U" => name Set.univ
local notation "R" => value putR
local notation "T" => value readR
local notation "V" => embed (Algebra.denote Term.closure)

theorem head_floor : app (value readL) floor = BOT := by
  apply le_antisymm _ (embed_bot_le _)
  apply le_of_app_le
  intro x
  have h := app_mono (app_mono (app_mono (floor_gap 0) (le_refl K)) (le_refl x)) (le_refl x)
  rw [readL_at,bot_apply]
  apply h.trans
  rw [gap,miss,sup_app,sup_app,sup_app,Orbit.shift_at,bot_apply,k_apply]
  apply sup_le le_rfl
  change app (app (comp BOT K) x) x ≤ BOT
  rw [comp_apply,bot_apply,bot_apply]

theorem head_region (s : Set ℕ) : app (value readL) (region s) = flag (0 ∈ s) := by
  have h : app (value readL) (region s) =
      app (value readL) floor ⊔ app (value readL) (name s) := by
    apply ext_app
    intro x
    simp only [readL_at,region,sup_app]
  have e : app (value readL) (name s) = flag (0 ∈ s) := lookup s 0
  rw [h,e,head_floor,sup_eq_right.mpr (embed_bot_le _)]

theorem head_first : app (value readL) (number 0) = I :=
  (head_region _).trans (flag_yes rfl)

theorem head_next (i : ℕ) : app (value readL) (number (i+1)) = BOT :=
  (head_region _).trans (flag_no (Nat.zero_ne_add_one i))

theorem previous_first : app (value previous) (number 0) = floor := by
  rw [previous,value_comp,comp_apply,filled,number,tail_region,
    show Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ by ext; simp,region_empty]

theorem next_floor : app (value next) floor = floor := by
  rw [next,value_comp,comp_apply,filled,sup_eq_left.mpr shift_floor]

theorem previous_floor : app (value previous) floor = floor := by
  rw [previous,value_comp,comp_apply,filled,sup_eq_left.mpr tail_floor]

def more := Term.comp readL (rayTerm readR)

theorem more_at (x : Completion) : app (value more) x = app (value readL) (ray T x) := by
  rw [more,value_comp,comp_apply,ray_at]

theorem more_zero : app (value more) (number 0) = BOT := by
  have d : app T (number 0) ≤ floor := by
    have h := previous_first
    rw [previous,value_comp,comp_apply,filled] at h
    exact le_sup_right.trans_eq h
  rw [more_at]
  exact le_antisymm ((app_mono le_rfl (closure_le d tail_floor)).trans_eq head_floor)
    (embed_bot_le _)

theorem more_next (i : ℕ) : app (value more) (number (i+1)) = I := by
  have a : app (value readL) (atom 0) = I := left I
  have u : ray T (number (i+1)) ≤ U :=
    closure_le (tail_upper (region_top _)) (tail_upper le_rfl)
  rw [more_at]
  exact le_antisymm (head_le (u.trans (name_le _))) (a.ge.trans
    (app_mono le_rfl (ray_before (Set.mem_singleton _) (Nat.zero_lt_succ i))))

end MaskStream

end Hstar.Observation.Completion
