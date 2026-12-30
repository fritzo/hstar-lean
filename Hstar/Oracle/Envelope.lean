module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.EquationReflection
import Hstar.Oracle.Callback
public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedOrder

/-! # A join agrees with an arbitrary predicate at every locally isolated point
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Envelope
open Reflection
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local infixl:70 " ◁ " => app

def Exposes (P : Completion → Prop) (x a b : Completion) :=
  x ◁ a ◁ b = K ∧ ∀ y, P y → ∀ f, y ◁ a ◁ b ◁ (f ◁ y) ◁ (f ◁ x) = f ◁ x

def Names (P : Completion → Prop) (p : Completion) :=
  ∀ x, (P x → x ≤ p) ∧ (x ≤ p → ∀ a b, Exposes P x a b → P x)

def hull (P : Completion → Prop) := ⨆ y : {y // P y}, y.val

variable {P : Completion → Prop} {x y a b : Completion}

theorem Exposes.minimal (h : Exposes P x a b) (i : P y) (l : y ≤ x) : y = x := by
  by_contra n
  obtain ⟨f,hx,hy⟩ := (separated_iff ..).mpr (fun j => n (le_antisymm l j))
  have e := h.2 y i f
  rw [hx,hy] at e
  have k := app_mono (app_mono (app_mono (app_mono l (le_refl a)) (le_refl b))
    (le_refl BOT)) (le_refl TOP)
  rw [e,h.1,k_apply] at k
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) k))

theorem Exposes.miss (h : Exposes P x a b) (i : P y) (n : y ≠ x) :
    y ◁ a ◁ b ◁ TOP ◁ BOT = BOT := by
  obtain ⟨f,hy,hx⟩ := (separated_iff ..).mpr (fun j => n (h.minimal i j))
  have e := h.2 y i f
  rwa [hx,hy] at e

theorem names (P : Completion → Prop) : Names P (hull P) := by
  intro x
  refine ⟨fun i => le_iSup (fun y : {y // P y} => y.val) ⟨x,i⟩,?_⟩
  intro e a b h
  by_contra n
  have k := app_mono (app_mono (app_mono (app_mono e (le_refl a)) (le_refl b))
    (le_refl TOP)) (le_refl BOT)
  rw [h.1,k_apply] at k
  simp only [hull,iSup_app_left] at k
  apply Behavior.bot_ne_top
  apply embedding.injective
  apply le_antisymm (embed_bot_le _)
  refine k.trans (iSup_le fun y => ?_)
  exact (h.miss y.property (fun j => n (j ▸ y.property))).le

end Envelope

end Hstar.Observation.Completion
