module

import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.DiagonalStep

/-! # Scott comparison with two branches and a test under all observations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Choice
open Hstar.Algebra
open Audit (act compose open_base)
open Delta (post Edges Steps)
local infixl:70 " ▹ " => Term.app
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
local notation "Z" => v(Term.k)
local notation "N" => v(Term.inr)
local notation "I" => v(Term.identity)
local notation "K" => Term.k
local notation "B" => v(Term.b)
local notation "F" => Term.k ▹ Term.identity
section
local infixl:70 " ⋆ " => Expr.app
local notation "c" => Expr.const (α := Fin 3)
local notation "x" => Expr.var (α := Fin 3) 1
local notation "y" => Expr.var (α := Fin 3) 0
local notation "f" => Expr.var (α := Fin 3) 2

def body : Expr (Fin 3) :=
  x ⋆ (y ⋆ c K ⋆ c (K ▹ F)) ⋆ (c .b ⋆ (y ⋆ c F) ⋆ f)

def step := Expr.closeFin body.bindFin.bindFin.bindFin
def test := Term.leastFixedPoint ▹ step

def choose : Expr (Fin 3) := c test ⋆ f ⋆ x ⋆ (y ⋆ f) ⋆ (y ⋆ x)
def left := Expr.closeFin choose.bindFin.bindFin.bindFin
def right := K ▹ Term.box

end

theorem test_at (x y : Audit.Open) :
    v(test) ⬝ x ⬝ y = x ⬝ (y ⬝ Z ⬝ v(K ▹ F)) ⬝ (B ⬝ (y ⬝ v(F)) ⬝ v(test)) := by
  have e : v(test) = v(step) ⬝ v(test) := Audit.unfold_fixed v(step)
  conv_lhs => rw [e]
  simp only [step,body,Audit.close,Audit.bind,Algebra.eval]
  rfl

theorem zz : v(test) ⬝ Z ⬝ Z = Z := by
  rw [test_at,Algebra.k_apply,Algebra.k_apply]

theorem zs (y : Audit.Open) : v(test) ⬝ Z ⬝ (N ⬝ y) = v(F) := by
  rw [test_at,Algebra.k_apply,Audit.inj,act,Algebra.k_apply]

theorem sz (x : Audit.Open) : v(test) ⬝ (N ⬝ x) ⬝ Z = v(F) := by
  rw [test_at,Audit.inj,Algebra.b_apply,Algebra.k_apply]

theorem ss (x y : Audit.Open) : v(test) ⬝ (N ⬝ x) ⬝ (N ⬝ y) = v(test) ⬝ x ⬝ y := by
  rw [test_at,Audit.inj,Algebra.b_apply,Audit.inj]

theorem left_at (x y f : Audit.Open) :
    v(left) ⬝ x ⬝ y ⬝ f = v(test) ⬝ x ⬝ y ⬝ (f ⬝ x) ⬝ (f ⬝ y) := by
  simp only [left,choose,Audit.close,Audit.bind,Algebra.eval]
  rfl

theorem right_at (x y f : Audit.Open) :
    v(right) ⬝ x ⬝ y ⬝ f = f ⬝ y := by
  rw [right,act,Algebra.k_apply,Term.box,act,Algebra.c_apply,Algebra.identity_apply]

theorem edges : Edges left right where
  corner := by
    apply open_base.ext
    intro f
    rw [left_at,zz,Algebra.k_apply,right_at]
  left x := by
    apply open_base.ext
    intro f
    rw [left_at,zs,act,Algebra.k_apply,Algebra.identity_apply,right_at]
  right x := by
    apply open_base.ext
    intro f
    rw [left_at,sz,act,Algebra.k_apply,Algebra.identity_apply,right_at]

theorem step_left : Steps left post := by
  intro x y
  apply open_base.ext
  intro f
  simp only [left_at,ss,post,act,Algebra.b_apply,Algebra.c_apply]

theorem step_right : Steps right post := by
  intro x y
  apply open_base.ext
  intro f
  simp only [right_at,post,act,Algebra.b_apply,Algebra.c_apply]

end Choice

end Hstar.Observation.Completion.Reflection
