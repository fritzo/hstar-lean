module

public import Hstar.Oracle.SwitchTest
public import Hstar.Oracle.SwitchCases
import Hstar.Oracle.LoopAgreement
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits

/-! # An unboxed power set from a switch that uses its first input linearly
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Diagonal
open Reflection DataTerms
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local infixl:70 " ◁ " => app

def Direct (D : Completion → Prop) :=
  ∀ P : Completion → Prop, ∃ p, ∀ x, D x → (x ≤ p ↔ P x)

def Linear (m : Completion) :=
  ∀ y, ∃ a b, ∀ x, m ◁ x ◁ y = x ◁ a ◁ b

variable {D : Completion → Prop} {m x : Completion}

theorem Switch.exact (h : Switch D m) (l : Linear m) (P : Completion → Prop) (i : D x) :
    x ≤ (⨆ y : {y // D y ∧ P y}, y.val) ↔ P x := by
  refine ⟨fun a => ?_,fun j => le_iSup (fun y : {y // D y ∧ P y} => y.val) ⟨x,i,j⟩⟩
  by_contra v
  obtain ⟨u,w,e⟩ := l x
  apply h.hits i
  rw [e]
  refine le_antisymm ((app_mono (app_mono (app_mono (app_mono a (le_refl u)) (le_refl w))
    (le_refl TOP)) (le_refl BOT)).trans ?_) (embed_bot_le _)
  simp only [iSup_app_left]
  apply iSup_le
  intro y
  rw [← e,h.off y.property.1 i (fun eq => v (eq ▸ y.property.2))]

theorem Switch.direct (h : Switch D m) (l : Linear m) : Direct D :=
  fun P => ⟨_,fun _ i => h.exact l P i⟩

theorem linear_use (w : Completion) : Linear (value Choice.use ◁ w) := by
  intro y
  let _ := Loop.algebra
  refine ⟨value Formal.first ◁ (w ◁ y),value Formal.second ◁ (w ◁ y),?_⟩
  intro x
  have e := Choice.use_at w x y
  simp only [Loop.denote] at e
  exact e

theorem observe (m e f : Completion) :
    let x := value Formal.second ◁ e
    let y := value Formal.first ◁ e
    value Choice.inspect ◁ m ◁ e ◁ f =
      m ◁ x ◁ y ◁ (f ◁ x) ◁ (m ◁ x ◁ x ◁ (f ◁ y) ◁ BOT) := by
  let _ := Loop.algebra
  have i := Choice.inspect_at m e f
  simp only [Loop.denote,value_bot] at i
  exact i

end Diagonal

end Hstar.Observation.Completion
