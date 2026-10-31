module

public import Hstar.DataConstructors

/-! # Shared payload merging for tagged constructors -/

@[expose] public section

namespace Hstar.Term

/-- λtag a b. tag (a ⊔ b). The tag never implicitly casts its payload. -/
def mergePayload : Term := Expr.closeFin
  ((.app (.var 2) (.app (.app (.const .j) (.var 1)) (.var 0)) :
    Expr (Fin 3)).bindFin.bindFin.bindFin)

end Hstar.Term

namespace Hstar.Observation.Behavior

def mergePayload (tag a : Behavior) : Behavior := app (app (Algebra.denote .mergePayload) tag) a

theorem mergePayload_apply (tag a b : Behavior) : app (mergePayload tag a) b = app tag (a ⊔ b) := by
  simp only [mergePayload, Term.mergePayload, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, Algebra.j_apply]
  rfl

end Hstar.Observation.Behavior
