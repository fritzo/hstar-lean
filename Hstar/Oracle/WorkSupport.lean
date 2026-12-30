module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ComplementMask
public import Hstar.Oracle.WorkTransitive

/-! # Zero tests commute with fixed points and absorb transitive closure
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

def detect (f : Completion) := d ◆ f

theorem eq {a b : Completion} (h : a = bot ↔ b = bot) : d ▹ a = d ▹ b := by
  by_cases k : a = bot
  · rw [k,h.mp k]
  rw [(div_top a).mpr k,(div_top b).mpr (mt h.mpr k)]

theorem test (a : Completion) : d ▹ a = bot ↔ a = bot := by
  refine ⟨fun h => Classical.byContradiction fun k => apart ?_,fun h => by rw [h,div_zero]⟩
  exact h.symm.trans ((div_top a).mpr k)

theorem fixedZero (f : Completion) : y ▹ f = bot ↔ f ▹ bot = bot := by
  refine ⟨fun h => ?_,fun k => le_antisymm (Y_le k.le) (embed_bot_le _)⟩
  have u := UniqueFix.unfold f
  rwa [h,eq_comm] at u

theorem zeroDetection (f : Completion) : detect f = bot ↔ f = bot := by
  constructor
  · intro e
    apply ext_app
    intro x
    rw [bot_apply,← test,← comp_apply,← detect,e,bot_apply]
  intro h
  apply ext_app
  intro x
  rw [h,detect,comp_apply,bot_apply,div_zero]

theorem distribute (x z : Completion) : d ▹ (x ⊔ z) = (d ▹ x) ⊔ (d ▹ z) := by
  by_cases h : x = bot
  · rw [h,div_zero,sup_eq_right.mpr (embed_bot_le _),sup_eq_right.mpr (embed_bot_le _)]
  have a : x ⊔ z ≠ bot := mt (join_zero ..).mp (fun k => h k.1)
  rw [(div_top _).mpr a,(div_top _).mpr h,sup_eq_left.mpr (le_embed_top _)]

theorem fixed (f : Completion) : y ▹ detect f = d ▹ (y ▹ f) := by
  rw [eq (fixedZero f)]
  by_cases k : f ▹ bot = bot
  · have a : detect f ▹ bot = bot := by rw [detect,comp_apply,k,div_zero]
    rw [(fixedZero _).mpr a,k,div_zero]
  rw [(div_top _).mpr k]
  apply le_antisymm (le_embed_top _)
  calc
    top = detect f ▹ bot := by rw [detect,comp_apply,(div_top _).mpr k]
    _ ≤ detect f ▹ (y ▹ detect f) := app_mono le_rfl (embed_bot_le _)
    _ = _ := (UniqueFix.unfold _).symm

theorem interval {f g : Completion} (a : f ≤ g) (b : g ≤ Saturate.right f) :
    detect g = detect f := by
  apply ext_app
  intro x
  rw [detect,detect,comp_apply,comp_apply]
  apply eq
  refine ⟨fun h => le_antisymm ((app_mono a le_rfl).trans_eq h) (embed_bot_le _),fun h => ?_⟩
  have t := app_mono b (le_refl x)
  rw [Saturate.right,comp_apply,closure_fixed (h.le.trans (embed_bot_le _)),h] at t
  exact le_antisymm t (embed_bot_le _)

theorem closure (f : Completion) : detect (v ▹ f) = d ⊔ detect f := by
  apply ext_app
  intro x
  rw [detect,detect,comp_apply,sup_app,comp_apply,← distribute]
  apply eq
  rw [join_zero]
  constructor
  · intro e
    exact ⟨le_antisymm ((le_closure _ _).trans_eq e) (embed_bot_le _),
      le_antisymm ((app_mono le_rfl (le_closure _ _)).trans ((map_closure_le _ _).trans_eq e))
        (embed_bot_le _)⟩
  rintro ⟨rfl,h⟩
  exact closure_fixed h.le

end Support

end Hstar.Observation.Completion.Reflection.Work
