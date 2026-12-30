module

import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.FiniteConversion

/-! # Two fixed programs testing local isolation by arbitrary observations
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Hull
open Hstar.Algebra
open Formal (first second)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
section
local infixl:70 " ⋆ " => Expr.app
local notation "u" => Expr.var (α := Fin 1) 0
local notation "c" => Expr.const (α := Fin 1)
local notation "f" => Expr.var (α := Fin 2) 0
local notation "e" => Expr.var (α := Fin 2) 1
local notation "v" => Expr.const (α := Fin 2)

/-- Input is the probe followed by the point, proposed name and old environment. -/
def selectBody : Expr (Fin 1) :=
  let z := c first ⋆ u
  let x := c first ⋆ (c second ⋆ u)
  x ⋆ (c first ⋆ z) ⋆ (c second ⋆ z)

def select := Expr.closeFin selectBody.bindFin

/-- An additional input point is attached at the head of the environment. -/
def inspectBody : Expr (Fin 2) :=
  let y := v first ⋆ e
  let z := v first ⋆ (v second ⋆ e)
  let x := v first ⋆ (v second ⋆ (v second ⋆ e))
  y ⋆ (v first ⋆ z) ⋆ (v second ⋆ z) ⋆ (f ⋆ y) ⋆ (f ⋆ x)

def inspect := Expr.closeFin inspectBody.bindFin.bindFin
def look := Term.box ◆ first ◆ second ◆ second

end
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
local notation "H" => v(first)
local notation "T" => v(second)

theorem select_at (e : D) :
    let z := H ⬝ e
    let x := H ⬝ (T ⬝ e)
    v(select) ⬝ e = x ⬝ (H ⬝ z) ⬝ (T ⬝ z) := by
  simp only [select,selectBody,Audit.close,Audit.bind,Algebra.eval]
  rfl

theorem inspect_at (e f : D) :
    let y := H ⬝ e
    let z := H ⬝ (T ⬝ e)
    let x := H ⬝ (T ⬝ (T ⬝ e))
    v(inspect) ⬝ e ⬝ f = y ⬝ (H ⬝ z) ⬝ (T ⬝ z) ⬝ (f ⬝ y) ⬝ (f ⬝ x) := by
  simp only [inspect,inspectBody,Audit.close,Audit.bind,Algebra.eval]
  rfl

theorem look_at (e f : D) : v(look) ⬝ e ⬝ f = f ⬝ (H ⬝ (T ⬝ (T ⬝ e))) := by
  simp only [look,Audit.compose,Term.box,Audit.act,Algebra.c_apply,Algebra.identity_apply]

end Hull

end Hstar.Observation.Completion.Reflection
