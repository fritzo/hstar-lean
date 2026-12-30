module

public import Hstar.Oracle.LoopRule
import Hstar.Oracle.AuditPrograms

/-! # Reading an orbit by its recursive eliminator
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Hstar.Algebra
open Reflection.Finite (Alphabet)
open Audit (act compose close bind unfold_fixed)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

/-- Arguments in order are a decoder, seed, step, recursive call, callback and index. -/
def body : Expr (Fin 6) :=
  .app (.app (.app (.var 5) (.var 0)) (.app (.var 1) (.var 4)))
    (.app (.var 2) (.app (.app (.const .b) (.var 1)) (.var 3)))

def step := Expr.closeFin body.bindFin.bindFin.bindFin.bindFin.bindFin.bindFin

def scan (dec : Term) := (Term.b ▹ Term.leastFixedPoint) ◆ (step ▹ dec)
def tape (a : Alphabet) := scan a.k ▹ a.z ▹ a.s
def stream (a : Alphabet) : Base := ⟨Term.c ▹ tape a,scan a.k⟩

variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)

theorem step_at (dec z s r f x : D) :
    v(step) ⬝ dec ⬝ z ⬝ s ⬝ r ⬝ f ⬝ x =
      dec ⬝ x ⬝ (f ⬝ z) ⬝ (r ⬝ (v(.b) ⬝ f ⬝ s)) := by
  simp only [step,body,close,Audit.bind,Algebra.eval]
  rfl

theorem scan_at (dec : Term) (z s : D) :
    v(scan dec) ⬝ z ⬝ s = v(.leastFixedPoint) ⬝ (v(step) ⬝ v(dec) ⬝ z ⬝ s) := by
  rw [scan,compose,act,Algebra.b_apply,act]

theorem unfold_at (dec : Term) (z s f x : D) :
    v(scan dec) ⬝ z ⬝ s ⬝ f ⬝ x =
      v(dec) ⬝ x ⬝ (f ⬝ z) ⬝ (v(scan dec) ⬝ z ⬝ s ⬝ (v(.b) ⬝ f ⬝ s)) := by
  rw [scan_at]
  conv_lhs => rw [unfold_fixed,step_at]

theorem tape_at (a : Alphabet) (f x : D) :
    v(tape a) ⬝ f ⬝ x =
      v(a.k) ⬝ x ⬝ (f ⬝ v(a.z)) ⬝ (v(tape a) ⬝ (v(.b) ⬝ f ⬝ v(a.s))) :=
  unfold_at a.k _ _ _ _

end Loop

end Hstar.Observation.Completion.Reflection
