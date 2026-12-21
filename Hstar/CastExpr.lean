module

public import Hstar.CastBound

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

inductive FiniteShape where
  | bool
  | prod (a b : FiniteShape)
  | sum (a b : FiniteShape)
  | maybe (a : FiniteShape)
  | arrow (a b : FiniteShape)

namespace FiniteShape

noncomputable def cast : FiniteShape → Behavior
  | .bool => boolCast
  | .prod a b => prodType a.cast b.cast
  | .sum a b => sumType a.cast b.cast
  | .maybe a => maybeType a.cast
  | .arrow a b => TypeConstruction.arrow a.cast b.cast

def rangeBound : FiniteShape → Nat
  | .bool => 4
  | .prod a b => a.rangeBound * b.rangeBound + 1
  | .sum a b => a.rangeBound + b.rangeBound + 2
  | .maybe a => a.rangeBound + 3
  | .arrow a b => b.rangeBound ^ a.rangeBound

def width : FiniteShape → Nat
  | .bool => 2
  | .prod a b => max 1 (a.width + b.width)
  | .sum a b => max 2 (max a.width b.width)
  | .maybe a => max 2 a.width
  | .arrow a b => a.rangeBound * b.width

theorem sound (s : FiniteShape) : CastBound s.cast s.rangeBound s.width := by
  induction s with
  | bool => exact CastBound.bool
  | prod _ _ ha hb => exact ha.prod hb
  | sum _ _ ha hb => exact ha.sum hb
  | maybe _ ha => exact ha.maybe
  | arrow _ _ ha hb => exact ha.arrow hb

theorem aConstructor (s : FiniteShape) (g : Behavior) :
    ∃ t : Finset JoinDegree.Instance, t.card ≤ s.width ∧
      app s.cast (app Behavior.aConstructor g) = app s.cast (t.sup (JoinDegree.callback g)) :=
  s.sound.selection.aConstructor s.sound.closed g

end FiniteShape

/-- If the function is already fixed by an arrow, the domain bound
discharges the uniform premise of the S rule without inserting a cast. -/
theorem SelectionBound.subs {a b f g : Behavior} {k d l : Nat}
    (h : SelectionBound d a) (ha : IsClosure a)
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
  exact h.degree ha _

inductive CastExpr where
  | input
  | const (v : Behavior)
  | choice (f g : CastExpr)
  | apply (domain : FiniteShape) (f g : CastExpr)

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
  | .apply a f g =>
    app (app (Algebra.denote .s) (Algebra.comp (precompose a.cast) f.denote)) g.denote

theorem apply_eq (a : FiniteShape) (f g : CastExpr) (x : Behavior) :
    app (apply a f g).denote x =
      app (app f.denote x) (app a.cast (app g.denote x)) := by
  rw [denote]
  refine (Algebra.s_apply _ _ _).trans ?_
  change app (app (Algebra.comp (precompose a.cast) f.denote) x) (app g.denote x) = _
  rw [Behavior.comp_apply, precompose_apply, Behavior.comp_apply]

def degree : CastExpr → Nat
  | .input => 1
  | .const _ => 0
  | .choice f g => max f.degree g.degree
  | .apply a f g => f.degree + a.width * g.degree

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
  | apply a f g hf hg =>
    have hp := (precompose_degree a.cast).comp hf
    rw [one_mul] at hp
    apply hp.subs hg
    intro y
    rw [Behavior.comp_apply, precompose_apply]
    exact a.sound.selection.degree a.sound.closed _

end CastExpr
end Hstar.TypeConstruction
