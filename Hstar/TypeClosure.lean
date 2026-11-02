module

public import Hstar.TypeIntersection
public import Hstar.ScopedExpr

/-!
# Atomic closures, hereditary conjugation, and recursion within closures

I is identity, s → t sends f to λx. t (f (s x)), and V is the corrected
least-closure operator. IsClosure t means V t = t. Recursive type formation
uses μ_V F = Y (V ∘ F), where Y is the operational least fixed point.
It is the least closure c with F c ≤ c. If F preserves closures, it also
satisfies the ordinary unfolding μ_V F = F (μ_V F).
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

def typeArrow : Term := Expr.closeFin
  ((.app (.var 2) (.app (.var 1) (.app (.var 3) (.var 0))) :
    Expr (Fin 4)).bindFin.bindFin.bindFin.bindFin)

def closureFixedPoint : Term := Expr.closeFin
  ((.app (.const .leastFixedPoint)
    (.app (.app (.const .b) (.const .closure)) (.var 0)) : Expr (Fin 1)).bindFin)

end Hstar.Term

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior

def IsClosure (t : Behavior) : Prop := closure t = t

theorem IsClosure.extensive {t : Behavior} (h : IsClosure t) (x : Behavior) : x ≤ app t x := by
  have hh := le_closure t x
  rwa [h] at hh

theorem IsClosure.idempotent {t : Behavior} (h : IsClosure t) (x : Behavior) :
    app t (app t x) = app t x := by
  have hh := closure_idempotent t x
  rwa [h] at hh

theorem isClosure_of_extensive_idempotent {t : Behavior}
    (he : ∀ x, x ≤ app t x) (hi : ∀ x, app t (app t x) = app t x) : IsClosure t := by
  apply ext
  intro x
  exact (closure_le t (he x) (hi x).le).antisymm
    ((app_mono le_rfl (le_closure t x)).trans (map_closure_le t x))

theorem isClosure_closure (t : Behavior) : IsClosure (closure t) :=
  isClosure_of_extensive_idempotent (le_closure t) (closure_idempotent t)

theorem isClosure_identity : IsClosure (Algebra.denote .identity) := by
  apply isClosure_of_extensive_idempotent
  · intro x
    exact (Observation.Behavior.identity_apply x).symm.le
  · intro x
    rw [Observation.Behavior.identity_apply]

theorem IsClosure.identity_le {t : Behavior} (h : IsClosure t) : Algebra.denote .identity ≤ t := by
  apply Algebra.le_of_app_le
  intro x
  exact (Algebra.identity_apply x).le.trans (h.extensive x)

theorem closure_le_of_isClosure {f t : Behavior} (ht : IsClosure t) (hft : f ≤ t) :
    closure f ≤ t := by
  apply Algebra.le_of_app_le
  intro x
  change app (closure f) x ≤ app t x
  apply closure_le f (ht.extensive x)
  exact (app_mono hft le_rfl).trans_eq (ht.idempotent x)

def arrow (s t : Behavior) : Behavior := app (app (Algebra.denote .typeArrow) s) t

theorem arrow_apply (s t f x : Behavior) :
    app (app (arrow s t) f) x = app t (app f (app s x)) := by
  simp only [arrow, Term.typeArrow, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem IsClosure.arrow {s t : Behavior} (hs : IsClosure s) (ht : IsClosure t) :
    IsClosure (TypeConstruction.arrow s t) := by
  apply isClosure_of_extensive_idempotent
  · intro f
    apply Algebra.le_of_app_le
    intro x
    change app f x ≤ app (app (TypeConstruction.arrow s t) f) x
    rw [arrow_apply]
    exact (app_mono le_rfl (hs.extensive x)).trans (ht.extensive _)
  · intro f
    apply ext
    intro x
    rw [arrow_apply, arrow_apply, hs.idempotent, ht.idempotent, arrow_apply]

def closedFixedPoint (f : Behavior) : Behavior :=
  fixed (Algebra.comp (Algebra.denote .closure) f)

theorem closureFixedPoint_apply (f : Behavior) :
    app (Algebra.denote .closureFixedPoint) f = closedFixedPoint f := by
  simp only [Term.closureFixedPoint, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  exact leastFixedPoint_apply _

theorem closedFixedPoint_unfold (f : Behavior) :
    closedFixedPoint f = closure (app f (closedFixedPoint f)) := by
  change fixed _ = _
  conv_lhs => rw [fixed_unfold]
  rw [Observation.Behavior.comp_apply]
  rfl

theorem isClosure_closedFixedPoint (f : Behavior) : IsClosure (closedFixedPoint f) := by
  rw [closedFixedPoint_unfold]
  exact isClosure_closure _

theorem closedFixedPoint_prefixed (f : Behavior) : app f (closedFixedPoint f) ≤ closedFixedPoint f := by
  have h : app f (closedFixedPoint f) ≤ closure (app f (closedFixedPoint f)) := by
    apply Algebra.le_of_app_le
    intro x
    exact (app_mono le_rfl (le_closure _ x)).trans (map_closure_le _ x)
  exact h.trans_eq (closedFixedPoint_unfold f).symm

theorem closedFixedPoint_le {f t : Behavior} (ht : IsClosure t) (hf : app f t ≤ t) :
    closedFixedPoint f ≤ t := by
  apply fixed_le
  rw [Observation.Behavior.comp_apply]
  change closure (app f t) ≤ t
  exact closure_le_of_isClosure ht hf

theorem closedFixedPoint_unfold_of_preserves (f : Behavior)
    (hf : ∀ t, IsClosure t → IsClosure (app f t)) :
    closedFixedPoint f = app f (closedFixedPoint f) :=
  (closedFixedPoint_unfold f).trans (hf _ (isClosure_closedFixedPoint f))

theorem closedFixedPoint_identity :
    closedFixedPoint (Algebra.denote .identity) = Algebra.denote .identity := by
  apply le_antisymm
  · apply closedFixedPoint_le isClosure_identity
    exact (Observation.Behavior.identity_apply _).le
  · exact (isClosure_closedFixedPoint _).identity_le

theorem raw_fixedPoint_identity : fixed (Algebra.denote .identity) = (⊥ : Behavior) := by
  apply le_antisymm _ _root_.bot_le
  apply fixed_le
  exact (Observation.Behavior.identity_apply _).le

theorem not_isClosure_bot : ¬ IsClosure (⊥ : Behavior) := by
  intro h
  have hh := h.extensive ⊤
  rw [bot_apply] at hh
  exact Observation.Behavior.bot_ne_top (_root_.bot_le.antisymm hh)

end Hstar.TypeConstruction
