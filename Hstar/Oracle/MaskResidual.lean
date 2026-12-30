module

public import Hstar.Oracle.MaskPower
public import Hstar.Oracle.MaskGap
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # The prime programs missing a coordinate
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
namespace MaskStream
open DataTerms

open Samples.Deflation
local notation "B" => embed (Algebra.denote Term.b)

def gap : ℕ → Completion
  | 0 => miss BOT
  | n + 1 => app B (miss (gap n))

theorem gap_prime (n : ℕ) : Prime (gap n) := by
  induction n with
  | zero => exact prime_bot.miss_prime
  | succ n ih => exact ih.miss_prime.post_prime

theorem atom_le (n : ℕ) : atom n ≤ I := place_le le_rfl n

theorem tail_eq {p : Completion} (d : p ≤ I) : app (value readR) p = app (out p) I := by
  apply ext_app
  intro x
  rw [readR_at,constant d,k_apply]

theorem gap_succ {p : Completion} (d : p ≤ I) (n : ℕ) :
    p ≤ gap (n + 1) ↔ app (value readR) p ≤ gap n := by
  rw [gap,retain_le_iff d,miss_iff (gap_prime n) (out_le d),tail_eq d]

theorem misses (i j : ℕ) : atom i ≤ gap j ↔ i ≠ j := by
  induction j generalizing i with
  | zero =>
    rw [gap,miss_iff prime_bot (atom_le i)]
    cases i with
    | zero =>
      refine iff_of_false (fun h => ?_) (fun h => h rfl)
      have u := app_mono (app_mono h (le_refl (app K I))) (le_refl I)
      change app (app (app (app (value putL) I) I) (app K I)) I ≤ _ at u
      rw [putL_at,identity_apply,identity_apply,k_apply,bot_apply,bot_apply] at u
      exact id_ne (le_antisymm u (embed_bot_le _))
    | succ i =>
      refine iff_of_true ?_ (Nat.succ_ne_zero _)
      apply le_of_app_le
      intro x
      apply le_of_app_le
      intro y
      rw [atom_succ,putR_at,identity_apply,bot_apply,strict (atom_le i)]
      exact embed_bot_le _
  | succ j ih =>
    rw [gap_succ (atom_le i)]
    cases i with
    | zero =>
      change app (value readR) (app (value putL) I) ≤ _ ↔ _
      rw [right_other (le_refl I)]
      exact iff_of_true (embed_bot_le _) (Nat.zero_ne_add_one _)
    | succ i =>
      rw [atom_succ,right,ih]
      exact ⟨fun h v => h (Nat.succ.inj v),fun h v => h (congrArg Nat.succ v)⟩

theorem by_coordinates (s : Set ℕ) : name s = ⨆ i : s, atom i.val := by
  apply le_antisymm
  · apply iSup_le
    intro i
    change place i (flag (i ∈ s)) ≤ _
    by_cases e : i ∈ s
    · rw [flag_yes e]
      exact le_iSup (fun i : s => atom i.val) ⟨i,e⟩
    rw [flag_no e]
    rw [place_bot]
    exact embed_bot_le _
  exact iSup_le fun i => (member i.val).mpr i.property

theorem gap_name (s : Set ℕ) (n : ℕ) : name s ≤ gap n ↔ n ∉ s := by
  rw [by_coordinates]
  refine ⟨fun h u => (misses n n).mp ((le_iSup (fun i : s => atom i.val) ⟨n,u⟩).trans h) rfl,
    fun h => iSup_le fun i => (misses ..).mpr (fun e => h (e ▸ i.property))⟩

theorem name_join (s t : Set ℕ) : name (s ∪ t) = name s ⊔ name t := by
  apply le_antisymm
  · rw [by_coordinates]
    refine iSup_le fun i => ?_
    rcases i.property with h|h
    · exact ((member i.val).mpr h).trans le_sup_left
    · exact ((member i.val).mpr h).trans le_sup_right
  exact sup_le (name_order.mpr Set.subset_union_left) (name_order.mpr Set.subset_union_right)

end MaskStream

end Hstar.Observation.Completion
