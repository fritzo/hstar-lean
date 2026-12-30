module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.ChoicesTree
public import Hstar.Oracle.DataTerms
public import Hstar.Oracle.UpperBoxes
import Hstar.Oracle.ChoicesCode
import Hstar.Oracle.ChoicesCorners

/-! # Two constant programs refute all unsound equations in the switch family
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Choices
open Reflection Generation DataTerms
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => Term.k
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◁ " => app

def always (i : Bool) := K ▹ (K ▹ (if i then K else K ▹ Term.identity))

theorem always_at (i : Bool) (x y a b : Completion) :
    value (always i) ◁ x ◁ y ◁ a ◁ b = if i then a else b := by
  cases i <;> simp only [always,value_app,Bool.false_eq_true,↓reduceIte]
  · change embed (Algebra.denote K) ◁ _ ◁ x ◁ y ◁ a ◁ b = _
    erw [k_apply,k_apply,k_apply,identity_apply]
  · change embed (Algebra.denote K) ◁ _ ◁ x ◁ y ◁ a ◁ b = _
    erw [k_apply,k_apply,k_apply]

namespace Tree

theorem run_always (i : Bool) (x y a b : Completion) (t : Tree) :
    run (value (always i)) x y a b t = (t.follow (fun _ _ => i)).read a b := by
  induction t with
  | tip => rfl
  | fork u v l r e d =>
    rw [run,always_at,follow,e,d]
    cases i <;> rfl

def Safe (t : Tree) := ∀ (D : Completion → Prop) m, t.Law D m → Upper.Full D

def axes (x : Completion) := x = BOT ∨ x = TOP

theorem not_full : ¬ Upper.Full axes := by
  intro h
  obtain ⟨p,e⟩ := h (· = TOP)
  have u := (e TOP (.inr rfl)).mpr rfl
  exact extremes ((e BOT (.inl rfl)).mp ((app_mono le_rfl (embed_bot_le _)).trans u))

variable {t : Tree}

theorem always_iff (i : Bool) :
    t.Law axes (value (always i)) ↔ t.follow (fun _ _ => i) = .second := by
  constructor
  · intro h
    have e := h BOT TOP (.inl rfl) (.inr rfl) (embed (Algebra.denote Term.identity))
    have j := h BOT BOT (.inl rfl) (.inl rfl) (embed (Algebra.denote Term.identity))
    rw [run_always,identity_apply,identity_apply] at e
    rw [run_always,identity_apply] at j
    generalize t.follow (fun _ _ => i) = a at e j ⊢
    cases a
    · exact (extremes e).elim
    · rfl
    · exact (extremes e).elim
    exact (extremes j.symm).elim
  intro h x y _ _ f
  rw [run_always,h]
  rfl

theorem refute (h : ¬ t.Passes) : ∃ i, t.Law axes (value (always i)) := by
  by_cases j : t.left = .second
  · exact ⟨true,(always_iff _).mpr j⟩
  exact ⟨false,(always_iff _).mpr (Classical.byContradiction fun k => h ⟨j,k⟩)⟩

theorem exact (f : t.Fits) : t.Safe ↔ t.Passes := by
  constructor
  · intro h
    by_contra n
    obtain ⟨i,k⟩ := refute n
    exact not_full (h _ _ k)
  exact fun p _ _ h => Upper.full_iff.mpr (h.isolated f p)

end Tree
end Choices

end Hstar.Observation.Completion
