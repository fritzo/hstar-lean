module

public import Hstar.Oracle.WorkSupportMask
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ComplementMask

/-! # One mask detects failure of strictness and two masks detect nonzero programs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Support
open Reflection.Complement (div_top div_zero apart join_zero)
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
local notation "d" => Completion.embed Behavior.div
local notation "v" => Completion.embed (Algebra.denote Term.closure)
local notation "y" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "i" => Completion.embed (Algebra.denote Term.identity)
local notation "j" => Completion.embed (Algebra.denote Term.j)
local infixr:60 " ◆ " => comp
local infixl:70 " ▹ " => app

theorem high (f : Completion) : mask f = top ↔ f ▹ bot ≠ bot := by
  constructor
  · intro h
    have a := congrArg (fun z => z ▹ bot ▹ bot) h
    rw [mask,j_apply,sup_eq_left.mpr (embed_bot_le _),detect,comp_apply,top_apply,top_apply] at a
    exact (div_top _).mp a
  intro h
  have k : detect f = top := by
    apply le_antisymm (le_embed_top _)
    apply top_of_bot
    rw [detect,comp_apply,(div_top _).mpr h]
  apply ext_app
  intro e
  rw [mask,k,j_apply,top_apply,sup_eq_left.mpr (le_embed_top _)]

theorem twice (f : Completion) : mask (mask f) = top ↔ f ≠ bot := by
  rw [high,mask,j_apply,sup_eq_left.mpr (embed_bot_le _)]
  exact not_congr (zeroDetection f)

theorem square (f : Completion) : mask (mask f) = (j ▹ d) ⊔ (d ▹ f) := by
  by_cases h : f = bot
  · change j ▹ detect (mask f) = _
    rw [detect_mask,h,div_zero,sup_eq_left.mpr (embed_bot_le _),sup_eq_left.mpr (embed_bot_le _)]
  rw [top_mask h,(div_top _).mpr h,sup_eq_right.mpr (le_embed_top _)]

theorem sharp : mask (mask bot) ≠ top := fun h => (twice bot).mp h rfl

end Support

end Hstar.Observation.Completion.Reflection.Work
