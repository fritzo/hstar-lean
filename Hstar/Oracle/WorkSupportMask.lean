module

public import Hstar.Oracle.WorkSupport
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ComplementMask

/-! # Iterating a zero mask three times gives the greatest program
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

def mask (f : Completion) := j ▹ detect f

theorem extens (a : Completion) : a ≤ d ▹ a := by
  by_cases h : a = bot
  · rw [h,div_zero]
  rw [(div_top _).mpr h]
  exact le_embed_top _

theorem extensive (f : Completion) : f ≤ detect f :=
  le_of_app_le fun x => (extens (f ▹ x)).trans_eq (comp_apply _ _ _).symm

theorem idem (f : Completion) : detect (detect f) = detect f := by
  apply ext_app
  intro x
  rw [detect,detect,comp_apply,comp_apply]
  exact eq (test _)

theorem complete (f : Completion) : v ▹ detect f = i ⊔ detect f := by
  apply ext_app
  intro x
  rw [sup_app,identity_apply]
  refine le_antisymm (closure_le le_sup_left ?_)
    (sup_le (le_closure ..) ((app_mono le_rfl (le_closure ..)).trans (map_closure_le ..)))
  by_cases h : f ▹ x = bot
  · have t : detect f ▹ x = bot := by rw [detect,comp_apply,h,div_zero]
    rw [t,sup_eq_left.mpr (embed_bot_le _),t]
    exact embed_bot_le _
  have t : detect f ▹ x = top := by rw [detect,comp_apply,(div_top _).mpr h]
  rw [t,sup_eq_right.mpr (le_embed_top _)]
  exact le_embed_top _

theorem detect_join (f : Completion) : detect (j ▹ f) = d ⊔ (d ▹ f) := by
  apply ext_app
  intro x
  rw [detect,comp_apply,j_apply,distribute,sup_app,sup_comm]
  by_cases h : f = bot
  · rw [h,div_zero,bot_apply]
  rw [(div_top _).mpr h,top_apply]

theorem detect_mask (f : Completion) : detect (mask f) = d ⊔ (d ▹ f) := by
  rw [mask,detect_join,eq (zeroDetection f)]

theorem top_mask {f : Completion} (n : f ≠ bot) : mask (mask f) = top := by
  change j ▹ detect (mask f) = top
  rw [detect_mask,(div_top _).mpr n,sup_eq_right.mpr (le_embed_top _)]
  apply ext_app
  intro x
  rw [j_apply,top_apply,sup_eq_left.mpr (le_embed_top _)]

theorem nonzero (f : Completion) : mask f ≠ bot := by
  intro h
  have e : mask f ▹ top = top := by rw [mask,j_apply,sup_eq_right.mpr (le_embed_top _)]
  rw [h,bot_apply] at e
  exact apart e

theorem cube (f : Completion) : mask (mask (mask f)) = top := top_mask (nonzero f)

theorem least (f : Completion) : y ▹ mask f = detect f := by
  apply le_antisymm
  · apply Y_le
    rw [mask,j_apply,sup_idem]
  rw [UniqueFix.unfold,mask,j_apply]
  exact le_sup_left

theorem y_mask (m : Completion) (h : ∀ x, m ▹ x = mask x) : y ▹ m = top := by
  have a : y ▹ m = mask (y ▹ m) := (UniqueFix.unfold m).trans (h _)
  calc
    _ = mask (y ▹ m) := a
    _ = mask (mask (y ▹ m)) := congrArg mask a
    _ = mask (mask (mask (y ▹ m))) := congrArg (mask ∘ mask) a
    _ = top := cube _

end Support

end Hstar.Observation.Completion.Reflection.Work
