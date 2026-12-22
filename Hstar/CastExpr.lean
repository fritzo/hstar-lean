module

public import Hstar.ShapeDegree

/-!
# A degree calculator for expressions with explicit argument casts

Constants may be arbitrary behaviors. At each application the expression
records the cast actually inserted on the argument. Both subexpressions
see the same input.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

/-- If the function is already fixed by an arrow, the domain bound
discharges the uniform premise of the S rule without inserting a cast. -/
theorem FiniteSelection.subs {a b f g : Behavior} {k d l : Nat}
    (h : FiniteSelection d a)
    (hf : JoinDegree k f) (hg : JoinDegree l g)
    (ht : ∀ x, app (TypeConstruction.arrow a b) (app f x) = app f x) :
    JoinDegree (k + d * l) (app (app (Algebra.denote .s) f) g) := by
  apply hf.subs hg
  intro x
  have he : app f x = Algebra.comp (Algebra.comp b (app f x)) a := by
    apply Behavior.ext
    intro y
    rw [Behavior.comp_apply, Behavior.comp_apply, ← arrow_apply, ht]
  rw [he]
  exact h.degree _

theorem SelectionBound.subs {a b f g : Behavior} {k d l : Nat}
    (h : SelectionBound d a) (ha : IsClosure a)
    (hf : JoinDegree k f) (hg : JoinDegree l g)
    (ht : ∀ x, app (TypeConstruction.arrow a b) (app f x) = app f x) :
    JoinDegree (k + d * l) (app (app (Algebra.denote .s) f) g) :=
  (h.finite ha).subs hf hg ht

inductive CastExpr where
  | input
  | const (v : Behavior)
  | choice (f g : CastExpr)
  | call (domain : BoundedShape) (f g : CastExpr)

namespace CastExpr

noncomputable def precompose (a : Behavior) : Behavior :=
  app (app (Algebra.denote .c) (Algebra.denote .b)) a

private theorem precompose_apply (a f : Behavior) :
    app (precompose a) f = Algebra.comp f a := Algebra.c_apply _ _ _

private theorem precompose_degree (a : Behavior) : JoinDegree 1 (precompose a) := by
  apply (joinDegree_one_iff _).mpr
  intro f g
  apply Behavior.ext
  intro x
  simp only [precompose_apply, Behavior.comp_apply, sup_app]

noncomputable def denote : CastExpr → Behavior
  | .input => Algebra.denote .identity
  | .const v => app (Algebra.denote .k) v
  | .choice f g => f.denote ⊔ g.denote
  | .call a f g =>
    app (app (Algebra.denote .s) (Algebra.comp (precompose a.cast) f.denote)) g.denote

theorem call_eq (a : BoundedShape) (f g : CastExpr) (x : Behavior) :
    app (call a f g).denote x =
      app (app f.denote x) (app a.cast (app g.denote x)) := by
  rw [denote]
  refine (Algebra.s_apply _ _ _).trans ?_
  change app (app (Algebra.comp (precompose a.cast) f.denote) x) (app g.denote x) = _
  rw [Behavior.comp_apply, precompose_apply, Behavior.comp_apply]

/-- A domain known to have finite range. -/
def apply (a : FiniteShape) (f g : CastExpr) : CastExpr := .call (.finite a) f g

theorem apply_eq (a : FiniteShape) (f g : CastExpr) (x : Behavior) :
    app (apply a f g).denote x =
      app (app f.denote x) (app a.cast (app g.denote x)) :=
  call_eq (.finite a) f g x

def degree : CastExpr → Nat
  | .input => 1
  | .const _ => 0
  | .choice f g => max f.degree g.degree
  | .call a f g => f.degree + a.consumerBound * g.degree

theorem sound (e : CastExpr) : JoinDegree e.degree e.denote := by
  induction e with
  | input =>
    apply (joinDegree_one_iff _).mpr
    intro x y
    simp only [denote, Behavior.identity_apply]
  | const v =>
    apply JoinDegree.zero_iff.mpr
    intro x
    simp only [denote, k_apply]
  | choice _ _ hf hg => exact hf.sup hg
  | call a f g hf hg =>
    have hp := (precompose_degree a.cast).comp hf
    rw [one_mul] at hp
    apply hp.subs hg
    intro y
    rw [Behavior.comp_apply, precompose_apply]
    exact a.consumer _

end CastExpr
end Hstar.TypeConstruction
