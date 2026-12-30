module

public import Hstar.Oracle.SwitchTerms
import Hstar.Oracle.AuditPrograms

/-! # Linear observations and a single diagonal check as finite programs
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Choice
open Hstar.Algebra
open Formal (first second)
open Audit (act open_base)
local infixl:70 " ▹ " => Term.app
section
local infixl:70 " ⋆ " => Expr.app
local notation "c" => Expr.const (α := Fin 3)
local notation "u" => Expr.var (α := Fin 3) 2
local notation "x" => Expr.var (α := Fin 3) 1
local notation "y" => Expr.var (α := Fin 3) 0

def useBody : Expr (Fin 3) :=
  x ⋆ (c first ⋆ (u ⋆ y)) ⋆ (c second ⋆ (u ⋆ y))

def use := Expr.closeFin useBody.bindFin.bindFin.bindFin

def checkBody : Expr (Fin 3) :=
  let a := c second ⋆ x
  let b := c first ⋆ x
  u ⋆ a ⋆ b ⋆ (y ⋆ a) ⋆ (u ⋆ a ⋆ a ⋆ (y ⋆ b) ⋆ c .bottom)

def inspect := Expr.closeFin checkBody.bindFin.bindFin.bindFin

def casesBody : Expr (Fin 1) :=
  let z := Expr.var (α := Fin 1) 0
  let k := Expr.const (α := Fin 1)
  let no := k (.k ▹ .identity)
  k .pair ⋆ (z ⋆ k .k ⋆ (k .k ⋆ no)) ⋆ (k .b ⋆ (z ⋆ no) ⋆ k test)

def arms := Expr.closeFin casesBody.bindFin

end
section
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
theorem use_at (w x y : D) :
    v(use) ⬝ w ⬝ x ⬝ y = x ⬝ (v(first) ⬝ (w ⬝ y)) ⬝ (v(second) ⬝ (w ⬝ y)) := by
  simp only [use,useBody,Audit.close,Audit.bind,Algebra.eval]
  rfl

theorem inspect_at (m e f : D) :
    let x := v(second) ⬝ e
    let y := v(first) ⬝ e
    v(inspect) ⬝ m ⬝ e ⬝ f =
      m ⬝ x ⬝ y ⬝ (f ⬝ x) ⬝ (m ⬝ x ⬝ x ⬝ (f ⬝ y) ⬝ v(.bottom)) := by
  simp only [inspect,checkBody,Audit.close,Audit.bind,Algebra.eval]
  rfl

end
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
local notation "K" => Term.k
local notation "F" => Term.k ▹ Term.identity

theorem arms_at (y : Audit.Open) :
    v(arms) ⬝ y = v(.pair) ⬝ (y ⬝ v(K) ⬝ v(K ▹ F)) ⬝ (v(.b) ⬝ (y ⬝ v(F)) ⬝ v(test)) := by
  simp only [arms,casesBody,Audit.close,Audit.bind,Algebra.eval,act]
  rfl

theorem linear : v(use) ⬝ v(arms) = v(test) := by
  apply open_base.ext
  intro x
  apply open_base.ext
  intro y
  rw [use_at,arms_at,Audit.fst_at,Audit.snd_at,test_at]

end Choice

end Hstar.Observation.Completion.Reflection
