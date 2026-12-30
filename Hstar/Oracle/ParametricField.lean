module

public import Hstar.Oracle.SwitchCases
import Hstar.Oracle.AuditPrograms

/-! # A fixed program reading both carrier parameters from the environment
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Parametric
open Hstar.Algebra
open Formal (first second)
section
local notation "c" => Expr.const (α := Fin 1)
local notation "z" => Expr.var (α := Fin 1) 0
local infixl:70 " ⋆ " => Expr.app
local notation "h" => c first
local notation "t" => c second

/-- Input order from the outside in is datum, set name, observer, switch parameters. -/
def body : Expr (Fin 1) :=
  let e := t ⋆ (t ⋆ z)
  let x := h ⋆ z
  let p := h ⋆ e
  let w := h ⋆ (t ⋆ e)
  let q := c Choice.inspect ⋆ (c Choice.use ⋆ w)
  let eqn a b := c .k ⋆ (c .pair ⋆ a ⋆ b)
  let i := eqn (c .c ⋆ p ⋆ x) (c .box ⋆ x)
  let j := eqn (p ⋆ (c Finite.unc ⋆ q ⋆ x)) (p ⋆ c .box)
  c .pair ⋆ i ⋆ j

def field := Expr.closeFin body.bindFin
end

variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
local notation "H" => v(first)
local notation "T" => v(second)
local notation "K" => v(Term.k)
local notation "C" => v(Term.c)
local notation "CI" => v(Term.box)
local notation "P" => v(Term.pair)

theorem field_at (z : D) :
    let e := T ⬝ (T ⬝ z)
    let x := H ⬝ z
    let p := H ⬝ e
    let w := H ⬝ (T ⬝ e)
    let q := v(Choice.inspect) ⬝ (v(Choice.use) ⬝ w)
    v(field) ⬝ z = P ⬝ (K ⬝ (P ⬝ (C ⬝ p ⬝ x) ⬝ (CI ⬝ x))) ⬝
      (K ⬝ (P ⬝ (p ⬝ (v(Finite.unc) ⬝ q ⬝ x)) ⬝ (p ⬝ CI))) := by
  simp only [field,body,Audit.close,Audit.bind,Algebra.eval]
  rfl

end Parametric

end Hstar.Observation.Completion.Reflection
