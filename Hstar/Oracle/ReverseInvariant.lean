module

public import Hstar.Oracle.ReverseLists
import Hstar.Oracle.AuditPrograms

/-! # Two implementations of a list action on continuations -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Machines
open Work
open scoped Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "C" => Term.c
local notation "B" => Term.b
local notation "L" => (Term.c ▹ Term.b)
local notation "S" => Term.s
local notation "D" => Variance.prepend

namespace Reverse

open TraceTest.Lists (revKey)
local notation "E" => (C ▹ I)
variable {A : Type} [CombinatoryAlgebra A]

local notation "V(" t ")" => (Algebra.denote t : A)

/-- Precomposition twice. -/
def dual := L ◆ L
def left := (L ▹ (B ▹ dual)) ◆ (E ▹ I)
def right := (B ▹ L) ◆ C
def update := S ◆ (B ▹ dual) ◆ E
def finish := C ◆ (B ▹ (E ▹ I))

theorem pre_at (f g x : A) : V(L) ⬝ f ⬝ g ⬝ x = g ⬝ (f ⬝ x) := by
  rw [Audit.act,Algebra.c_apply,Algebra.b_apply]

theorem eval_at (x y : A) : V(E) ⬝ x ⬝ y = y ⬝ x := by
  rw [Audit.act,Algebra.c_apply,Algebra.identity_apply]

theorem add_at (a t z h : A) : V(D) ⬝ a ⬝ t ⬝ z ⬝ h = h ⬝ a ⬝ (t ⬝ z ⬝ h) := by
  rw [Variance.prepend,Audit.compose,Audit.compose,Algebra.b_apply,Algebra.s_apply,eval_at]

theorem left_at (t h : A) :
    V(left) ⬝ t ⬝ h = t ⬝ V(I) ⬝ (V(B) ⬝ V(dual) ⬝ h) := by
  rw [left,Audit.compose,Audit.act L,pre_at,Audit.act E,eval_at]
  rfl

theorem right_at (t h : A) : V(right) ⬝ t ⬝ h = V(L) ⬝ (V(C) ⬝ t ⬝ h) := by
  rw [right,Audit.compose,Audit.act,Algebra.b_apply]

theorem update_at (a u h : A) :
    V(update) ⬝ a ⬝ u ⬝ h = V(dual) ⬝ (h ⬝ a) ⬝ (u ⬝ h) := by
  rw [update,Audit.compose,Audit.compose,Algebra.s_apply,Audit.act,Algebra.b_apply,eval_at]

theorem finish_at (t z h : A) : V(finish) ⬝ t ⬝ z ⬝ h = t ⬝ h ⬝ V(I) ⬝ z := by
  rw [finish,Audit.compose,Algebra.c_apply,Audit.act,Algebra.b_apply,Audit.act,eval_at]

theorem rev_at (t z h : A) :
    V(revKey) ⬝ t ⬝ z ⬝ h = t ⬝ V(I) ⬝ (V(B) ⬝ V(L) ⬝ h) ⬝ z := by
  rw [revKey,Audit.compose,Audit.compose,Algebra.c_apply,Audit.act L,pre_at,Audit.act E,eval_at]
  rfl

end Reverse

end Hstar.Observation.Completion.Reflection.FirstOrder.Machines
