module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.EquationReflection
public import Hstar.Oracle.UpperBoxes

/-! # One switch equation for relative comprehension
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Diagonal
open Generation Reflection
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local infixl:70 " ◁ " => app

/-- On the diagonal both choices pass the observation.
Off the diagonal the outer switch can pass the second result. -/
def Switch (D : Completion → Prop) (m : Completion) :=
  ∀ x y, D x → D y → ∀ f, m ◁ x ◁ y ◁ (f ◁ x) ◁ (m ◁ x ◁ x ◁ (f ◁ y) ◁ BOT) = f ◁ y

variable {D : Completion → Prop} {m x y : Completion}
namespace Switch

theorem diagonal (h : Switch D m) (i : D x) (a : Completion) :
    m ◁ x ◁ x ◁ a ◁ (m ◁ x ◁ x ◁ a ◁ BOT) = a := by
  have e := h x x i i (K ◁ a)
  rwa [k_apply] at e

theorem hits (h : Switch D m) (i : D x) : m ◁ x ◁ x ◁ TOP ◁ BOT ≠ BOT := by
  intro v
  have j := h.diagonal i TOP
  rw [v,v] at j
  exact Behavior.bot_ne_top (embedding.injective j)

theorem misses (h : Switch D m) (i : D x) (j : D y) (u : ¬ x ≤ y) :
    m ◁ x ◁ y ◁ TOP ◁ BOT = BOT := by
  obtain ⟨f,hx,hy⟩ := (separated_iff ..).mpr u
  have e := h x y i j f
  rw [hx,hy] at e
  exact le_antisymm ((app_mono le_rfl (embed_bot_le _)).trans_eq e) (embed_bot_le _)

theorem discrete (h : Switch D m) (i : D x) (j : D y) (v : x ≤ y) : x = y := by
  by_contra u
  have a := h.misses j i (fun w => u (le_antisymm v w))
  exact h.hits i (le_antisymm ((app_mono (app_mono (app_mono (app_mono le_rfl v)
    le_rfl) le_rfl) le_rfl).trans_eq a) (embed_bot_le _))

theorem off (h : Switch D m) (i : D x) (j : D y) (v : x ≠ y) (a : Completion) :
    m ◁ x ◁ y ◁ a ◁ BOT = BOT := by
  have u := h.misses i j (fun e => v (h.discrete i j e))
  exact le_antisymm ((app_mono (app_mono le_rfl (le_embed_top _)) le_rfl).trans_eq u)
    (embed_bot_le _)

theorem isolated (h : Switch D m) : Isolated D := by
  apply isolated_of_singletons
  intro x i
  let probe := comp (app box BOT) (comp (app box TOP) (m ◁ x))
  refine ⟨probe,fun y j => ?_⟩
  unfold probe
  rw [comp_apply,comp_apply,box_at,box_at]
  constructor
  · rintro p rfl
    exact h.hits i p
  exact fun v => h.off i j (Ne.symm v) TOP

theorem full (h : Switch D m) : Upper.Full D :=
  Upper.full_iff.mpr h.isolated

end Switch
end Diagonal

end Hstar.Observation.Completion
