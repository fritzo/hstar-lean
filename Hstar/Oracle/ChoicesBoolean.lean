module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.ChoicesTree
import Hstar.Oracle.ChoicesCorners
import Hstar.Oracle.ChoicesProbe
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.SetLike

/-! # Exact behavior of the switch grammar on a correct Boolean comparison
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Choices.Tree
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local infixl:70 " ◁ " => app

def Boolean (D : Completion → Prop) (m : Completion) :=
  ∀ x y, D x → D y → ∀ a b,
    (x = y → m ◁ x ◁ y ◁ a ◁ b = a) ∧ (x ≠ y → m ◁ x ◁ y ◁ a ◁ b = b)

variable {D : Completion → Prop} {m x y : Completion} {t : Tree}

theorem run_eq (c : Boolean D m) (i : D x) (a b : Completion) (t : Tree) :
    run m x x a b t = t.left.read a b := by
  induction t with
  | tip => rfl
  | fork u v l r h _ =>
    rw [run,arg_same,arg_same,(c _ _ i i _ _).1 rfl,h]
    rfl

theorem run_ne (c : Boolean D m) (i : D x) (j : D y) (e : x ≠ y)
    (a b : Completion) (t : Tree) :
    run m x y a b t = t.unequal.read a b := by
  induction t with
  | tip => rfl
  | fork u v l r h k =>
    rw [run]
    cases u <;> cases v
    · exact ((c _ _ j j _ _).1 rfl).trans h
    · exact ((c _ _ j i _ _).2 (Ne.symm e)).trans k
    · exact ((c _ _ i j _ _).2 e).trans k
    exact ((c _ _ i i _ _).1 rfl).trans h

theorem Fits.law (f : t.Fits) (c : Boolean D m) : t.Law D m := by
  intro x y i j g
  by_cases e : x = y
  · subst y
    rw [run_eq c i]
    rcases f.1 with a|a <;> rw [a] <;> rfl
  rw [run_ne c i j e,f.2]
  rfl

private theorem unequal_iff (c : Boolean D m) (h : t.Law D m)
    (i : D x) (j : D y) (n : ¬ x ≤ y) : t.unequal = .second := by
  have e : x ≠ y := fun a => n a.le
  have a := h.misses i j n
  have b := h x y i j (K ◁ TOP)
  rw [run_ne c i j e] at a
  rw [k_apply,k_apply,run_ne c i j e] at b
  generalize t.unequal = z at a b ⊢
  cases z
  · exact (extremes a.symm).elim
  · rfl
  · exact (extremes b).elim
  exact (extremes a.symm).elim

theorem fits_iff (c : Boolean D m) (i : D x) (j : D y) (n : x ≠ y) :
    t.Fits ↔ t.Law D m := by
  refine ⟨fun f => f.law c,fun h => ⟨?_,?_⟩⟩
  · have a := h.diag i BOT
    have b := h.diag i TOP
    rw [run_eq c i] at a b
    generalize t.left = z at a b ⊢
    cases z
    · exact .inl rfl
    · exact .inr rfl
    · exact (extremes b).elim
    exact (extremes a.symm).elim
  by_cases v : x ≤ y
  · exact unequal_iff c h j i (fun u => n (le_antisymm v u))
  exact unequal_iff c h i j v

end Choices.Tree

end Hstar.Observation.Completion
