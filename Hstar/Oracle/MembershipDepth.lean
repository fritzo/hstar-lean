module

import Mathlib.Tactic.Finiteness.Attr
public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Push
import Mathlib.Tactic.Simproc.ExistsAndEq
public import Hstar.Oracle.RowZFC

/-! # Finite paths in a set

Inductive sets admit arbitrarily long finite membership paths.
For each length, the starting points form a set by partial images.
No standardness assumption on the model is needed.
-/

@[expose] public section
namespace Hstar.Membership.Relations
variable {α : Type} (e : Rel α) (a : α)

def Depth : ℕ → α → Prop
  | 0, _ => True
  | n + 1, x => ∃ y, e y a ∧ e y x ∧ Depth n y

variable {e a} {x : α} {n m : ℕ}

theorem Depth.down (h : Depth e a n x) (j : m ≤ n) : Depth e a m x := by
  induction m generalizing n x with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ j).elim
    | succ n =>
      obtain ⟨y,i,k,l⟩ := h
      exact ⟨y,i,k,ih l (Nat.le_of_succ_le_succ j)⟩

def Unbounded (e : Rel α) (a : α) := ∀ n, ∃ x, e x a ∧ Depth e a n x

theorem Limit.paths (h : Limit e) : ∃ a, Unbounded e a := by
  obtain ⟨a,⟨x,i,_⟩,j⟩ := h
  refine ⟨a,fun n => ?_⟩
  induction n with
  | zero => exact ⟨x,i,trivial⟩
  | succ n ih =>
    obtain ⟨y,k,l⟩ := ih
    obtain ⟨z,m,u⟩ := j y k
    exact ⟨z,m,y,k,(u y).mpr (.inr rfl),l⟩

variable {ok : Rel α → Prop}

/-- One partial identity step filters a set to its members which
meet the preceding set. -/
theorem Universe.filter_intersects (u : Universe e ok) (a b : α) :
    Small e (fun x => e x a ∧ ∃ y, e y x ∧ e y b) := by
  have p : ok (fun _ y => e y b) := by
    have h := u.comp (u.point b) u.rows
    exact transport h (by simp)
  have h := u.meet u.eq (u.cross u.rows p)
  obtain ⟨c,k⟩ := u.maps h (fun _ _ _ i j => i.1.symm.trans j.1) a
  refine ⟨c,fun x => (k x).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,i,rfl,j⟩
    exact ⟨i,j⟩
  rintro ⟨i,j⟩
  exact ⟨x,i,rfl,j⟩

theorem Universe.depth (u : Universe e ok) (a : α) (n : ℕ) :
    Small e (fun x => e x a ∧ Depth e a n x) := by
  induction n with
  | zero => exact ⟨a,fun _ => (and_iff_left trivial).symm⟩
  | succ n ih =>
    obtain ⟨b,j⟩ := ih
    obtain ⟨c,k⟩ := u.filter_intersects a b
    refine ⟨c,fun x => (k x).trans (and_congr_right fun _ => ?_)⟩
    exact exists_congr fun y => by rw [j]; exact and_left_comm

end Hstar.Membership.Relations
