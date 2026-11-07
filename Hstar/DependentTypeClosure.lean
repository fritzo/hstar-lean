module

public import Hstar.TypeClosure
import Hstar.BasicTypes

/-!
# Closure-valued dependent function types

V denotes the least-closure operator. For a domain closure a and a
closure-valued family b, dependentArrow a b sends f to
λx. b (a x) (f (a x)). The family need only be closure-valued on the
fixed points of a. This is a type-constructor theorem; it does not specify
a translation of typed terms or prove soundness of a typing calculus.
-/

@[expose] public section

namespace Hstar.Term

def dependentArrow : Term := Expr.closeFin
  ((.app (.app (.var 2) (.app (.var 3) (.var 0)))
    (.app (.var 1) (.app (.var 3) (.var 0))) :
    Expr (Fin 4)).bindFin.bindFin.bindFin.bindFin)

end Hstar.Term

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior

def dependentArrow (a b : Behavior) : Behavior :=
  app (app (Algebra.denote .dependentArrow) a) b

theorem dependentArrow_apply (a b f x : Behavior) :
    app (app (dependentArrow a b) f) x = app (app b (app a x)) (app f (app a x)) := by
  simp only [dependentArrow, Term.dependentArrow, Expr.denote_closeFin,
    Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  rfl

theorem IsClosure.dependentArrow {a b : Behavior} (ha : IsClosure a)
    (hb : ∀ x, app a x = x → IsClosure (app b x)) :
    IsClosure (TypeConstruction.dependentArrow a b) := by
  apply isClosure_of_extensive_idempotent
  · intro f
    apply Observation.Behavior.le_of_app_le
    intro x
    rw [dependentArrow_apply]
    exact (app_mono le_rfl (ha.extensive x)).trans
      ((hb _ (ha.idempotent x)).extensive _)
  · intro f
    apply Observation.Behavior.ext
    intro x
    rw [dependentArrow_apply, dependentArrow_apply, ha.idempotent,
      (hb _ (ha.idempotent x)).idempotent, dependentArrow_apply]

theorem dependentArrow_constant (a b : Behavior) :
    dependentArrow a (app (Algebra.denote .k) b) = arrow a b := by
  apply Observation.Behavior.ext
  intro f
  apply Observation.Behavior.ext
  intro x
  rw [dependentArrow_apply, Observation.Behavior.k_apply, arrow_apply]

/-- Type passing over V forms a closure whenever the family is a closure
at every closure argument. -/
theorem isClosure_forall_closures (b : Behavior)
    (hb : ∀ a, IsClosure a → IsClosure (app b a)) :
    IsClosure (dependentArrow (Algebra.denote .closure) b) :=
  (show IsClosure (Algebra.denote .closure) from closure_universe).dependentArrow
    (fun a ha => hb a ha)

/-- With ordinary term erasure, even the simply typed identity would
require the domain closure itself to equal identity. -/
theorem IsClosure.arrow_identity_iff {a : Behavior} (ha : IsClosure a) :
    app (TypeConstruction.arrow a a) (Algebra.denote .identity) = Algebra.denote .identity ↔
      a = Algebra.denote .identity := by
  have he : app (TypeConstruction.arrow a a) (Algebra.denote .identity) = a := by
    apply Observation.Behavior.ext
    intro x
    rw [arrow_apply, Observation.Behavior.identity_apply, ha.idempotent]
  rw [he]

end Hstar.TypeConstruction
