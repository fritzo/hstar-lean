module

public import Hstar.Oracle.UpperBoxes
import Hstar.Oracle.EquationReflection
import Hstar.Oracle.CompletedOrder

/-! # A diagonal of program observations from three equations
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Diagonal
open Generation Reflection
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

/-- Strictness and agreement on arbitrary observations force the
program off the diagonal. No decision procedure for equality is assumed. -/
def Certified (D : Completion → Prop) (s : Completion) :=
  (∀ x, D x → app (app s x) x = I) ∧
  ∀ x y, D x → D y → app (app (app s x) y) BOT = BOT ∧
    comp (app (app s x) y) (app box x) = comp (app (app s x) y) (app box y)

variable {D : Completion → Prop} {s x y : Completion}

theorem zero {f : Completion} (i : app f BOT = BOT)
    (e : comp f (app box x) = comp f (app box y)) (u : ¬ x ≤ y) : f = BOT := by
  obtain ⟨t,a,b⟩ := (separated_iff x y).mpr u
  have v := congrArg (fun z => app z t) e
  rw [comp_apply,comp_apply,box_at,box_at,a,b,i] at v
  exact le_antisymm (bot_of_top v.le) (embed_bot_le _)

theorem Certified.off (h : Certified D s) (i : D x) (j : D y) (v : x ≠ y) :
    app (app s x) y = BOT := by
  obtain ⟨b,e⟩ := h.2 x y i j
  by_cases t : x ≤ y
  · exact zero b e.symm (fun u => v (le_antisymm t u))
  exact zero b e t

theorem Certified.isolated (h : Certified D s) : Isolated D := by
  apply isolated_of_singletons
  intro x i
  refine ⟨app s x,fun y j => ⟨?_,fun v => h.off i j (Ne.symm v)⟩⟩
  rintro b rfl
  rw [h.1 _ i] at b
  exact Plotkin.idB_ne_bot (embedding.injective b)

theorem Certified.full (h : Certified D s) : Upper.Full D :=
  Upper.full_iff.mpr h.isolated

end Diagonal

end Hstar.Observation.Completion
