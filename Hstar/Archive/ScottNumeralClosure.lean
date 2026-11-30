module

public import Hstar.Polynomial.Payloads
public import Hstar.AlgebraicCasts
import Hstar.AlgebraicTypes

/-! # Recursive Scott numeral casts unfold without an outer V -/

@[expose] public section

namespace Hstar.Term

/-- λt. MAAYBE ∘ map(t), with map(t) acting only on the SOME payload. -/
def scottNumeralStep : Term := Expr.closeFin
  ((let arr (a b : Expr (Fin 1)) := .app (.app (.const .typeArrow) a) b
    let i : Expr (Fin 1) := .const .identity
    .app (.app (.const .b) (.const .rawMaaybe)) (arr i (arr (arr (.var 0) i) i)) :
    Expr (Fin 1)).bindFin)

def scottNumeralCast : Term := .app .closureFixedPoint .scottNumeralStep

end Hstar.Term

namespace Hstar.TypeConstruction.ScottNumeral

open Observation (Behavior)
open Observation.Behavior

def fields (t : Behavior) : Fin 2 → List Behavior := Fin.cases [t] (Fin.cases [] Fin.elim0)

theorem step_apply (t : Behavior) :
    app (Algebra.denote .scottNumeralStep) t =
      Algebra.comp rawMaaybe (Polynomial.payloadMap (fields t)) := by
  simp only [Term.scottNumeralStep, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem step_preserves_closures (t : Behavior) (ht : IsClosure t) :
    IsClosure (app (Algebra.denote .scottNumeralStep) t) := by
  rw [step_apply]
  apply maaybeCast.payloadMap_comp_isClosure (fields t)
  · intro i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  · intro i c hc
    cases i using Fin.cases with
    | zero =>
      have he : c = t := List.mem_singleton.mp hc
      rwa [he]
    | succ i =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact False.elim (List.not_mem_nil hc)

def cast : Behavior := Algebra.denote .scottNumeralCast

theorem cast_eq_closedFixedPoint : cast = closedFixedPoint (Algebra.denote .scottNumeralStep) :=
  closureFixedPoint_apply _

theorem cast_isClosure : IsClosure cast := by
  rw [cast_eq_closedFixedPoint]
  exact isClosure_closedFixedPoint _

/-- The recursive cast satisfies ordinary unfolding, with no V wrapper. -/
theorem cast_unfold : cast = Algebra.comp rawMaaybe (Polynomial.payloadMap (fields cast)) := by
  calc
    cast = app (Algebra.denote .scottNumeralStep) cast := by
      rw [cast_eq_closedFixedPoint]
      exact closedFixedPoint_unfold_of_preserves _ step_preserves_closures
    _ = _ := step_apply cast

end Hstar.TypeConstruction.ScottNumeral
