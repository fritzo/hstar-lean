module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FourProbes
import Hstar.Oracle.RelabelDiagonal

/-! # A nonempty response supported at one coordinate determines the entire operation -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
open DataTerms (value value_app)
variable {ι : Type*} {F : (ι → Completion) → Completion}

variable (h : Natural F)
include h
namespace Natural

theorem focus {i : ι} {mask : ι → Completion} (u : ∀ j, j ≠ i → mask j = BOT)
    (k : mask i = I) (v : F mask ≠ BOT) (xs : ι → Completion) : F xs = xs i := by
  have obs (p : Completion) : F mask •ₐ (p •ₐ F xs) = F mask •ₐ (p •ₐ xs i) := by
    rw [← h.arbitrary,← h.ap,← show F (fun _ => p •ₐ xs i) = p •ₐ xs i from h.fixes _,
      ← h.ap]
    apply congrArg F
    funext j
    by_cases z : j = i
    · rw [z]
    rw [u j z,bot_apply,bot_apply]
  have dead : F mask •ₐ BOT = BOT := by
    have m := h.ap mask (fun _ => BOT)
    rw [show F (fun _ => BOT) = BOT from h.fixes _] at m
    rw [← m]
    refine Eq.trans (congrArg F ?_) (h.fixes BOT)
    funext j
    by_cases z : j = i
    · rw [z,k,identity_apply]
    rw [u j z,bot_apply]
  apply le_antisymm
  · by_contra l
    obtain ⟨p,a,b⟩ := (Reflection.separated_iff ..).mpr l
    have j := obs p
    rw [a,b,dead] at j
    exact v (le_antisymm (bot_of_top j.le) (embed_bot_le _))
  by_contra l
  obtain ⟨p,a,b⟩ := (Reflection.separated_iff ..).mpr l
  have j := obs p
  rw [a,b,dead] at j
  exact v (le_antisymm (bot_of_top j.ge) (embed_bot_le _))

end Natural

end Hstar.Observation.Completion.Relabel
