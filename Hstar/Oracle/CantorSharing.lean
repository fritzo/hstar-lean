module

public import Hstar.Oracle.CantorIndex
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ChoicesCorners
public import Hstar.Oracle.BitStreams
public import Hstar.Oracle.CantorHorn

/-! # A linear list of shared deductions for a query with exponentially many prefixes -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery.Cantor
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Streams (initial_num)
open StreamOrder (bit bit_at)
open ScottData (vk)

theorem nonempty (b : Bool) : bit b ≠ BOT := by
  intro e
  have v := bit_at b TOP TOP
  rw [e,bot_apply,bot_apply,ite_self] at v
  exact Choices.extremes v

theorem stops (b : Bool) : ¬ constant b •ₐ BOT ≤ BOT := by
  have e : constant b •ₐ BOT = bit b := by rw [constant,value_app,vk,value,letter_at]; rfl
  rw [e]
  exact fun i => nonempty _ (le_antisymm i (embed_bot_le _))

def steps : ℕ → List Completion
  | 0 => [atBit 0, constant false, constant true]
  | n+1 => atBit (n+1) :: steps n

theorem present (n : ℕ) : atBit n ∈ steps n := by cases n <;> simp [steps]

theorem small (n : ℕ) : Checked (steps n) ∧ (steps n).length = n + 3 := by
  induction n with
  | zero =>
    rw [steps]
    exact ⟨.split _ (.stop _ (.stop _ .nil (stops _)) (stops _))
      (by simp [immediately]) (by simp [immediately]),rfl⟩
  | succ n ih =>
    rw [steps,List.length_cons,ih.2]
    refine ⟨.split _ ih.1 ?_ ?_,rfl⟩ <;> rw [forget] <;> exact present _

theorem depth_iff (n d : ℕ) : enough (atBit n) d ↔ n < d := by
  have e (s : ℕ → Bool) : atBit n •ₐ approx s d ≠ BOT ↔ n < d := by
    rw [atBit_apply,approx,app_embed,initial_num]
    split
    · next j => exact iff_of_true (nonempty _) j
    next j => exact iff_of_false (fun k => k rfl) j
  exact ⟨fun k => (e _).mp (k (fun _ => false)),fun k s => (e s).mpr k⟩

end Hstar.Observation.Completion.Discovery.Cantor
