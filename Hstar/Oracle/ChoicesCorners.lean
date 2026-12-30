module

import Hstar.TopSplit
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.UniqueRows
public import Hstar.Oracle.CompletedApplication

/-! # Every strict binary program is disjunctive on the two extremes
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Choices
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local infixl:70 " ◁ " => app

theorem extremes : BOT ≠ TOP := fun e => Behavior.bot_ne_top (embedding.injective e)

theorem corner {f : Completion}
    (l : f ◁ TOP ◁ BOT = BOT) (r : f ◁ BOT ◁ TOP = BOT) : f ◁ TOP ◁ TOP = BOT := by
  apply le_antisymm _ (embed_bot_le _)
  conv_lhs => rw [← iSup_embed_below f,iSup_app_left,iSup_app_left]
  apply iSup_le
  intro b
  rw [app_embed,app_embed,embed_le_iff]
  apply le_of_eq
  by_contra n
  have z {x y : Behavior} (i : f ◁ embed x ◁ embed y = BOT) :
      Behavior.app (Behavior.app b.val x) y = ⊥ := by
    have t := (app_mono (app_mono b.property (le_refl (embed x))) (le_refl (embed y))).trans_eq i
    rw [app_embed,app_embed,embed_le_iff] at t
    exact le_bot_iff.mp t
  exact (Behavior.app_top_top_ne_bot _ n).elim (fun u => u (z l)) (fun u => u (z r))

theorem vertical {f : Completion} (s : f ◁ BOT = BOT) :
    f ◁ TOP = BOT ∨ f ◁ TOP = TOP := by
  by_cases n : f = BOT
  · exact .inl (n ▸ bot_apply _)
  exact .inr (DataPrograms.open_gate s n)

theorem corners {f : Completion} (s : f ◁ BOT ◁ BOT = BOT) :
    (f ◁ BOT ◁ TOP = BOT ∨ f ◁ BOT ◁ TOP = TOP) ∧
    (f ◁ TOP ◁ BOT = BOT ∨ f ◁ TOP ◁ BOT = TOP) := by
  refine ⟨vertical s,?_⟩
  let g := comp (app box BOT) f
  have a (u : Completion) : g ◁ u = f ◁ u ◁ BOT := by
    unfold g
    rw [comp_apply,box_at]
  rw [← a]
  exact vertical ((a _).trans s)

end Choices

end Hstar.Observation.Completion
