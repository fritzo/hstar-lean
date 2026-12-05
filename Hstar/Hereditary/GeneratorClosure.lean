module

public import Hstar.TypeClosure
import Hstar.JoinContinuity
import Hstar.A.Reduction
public import Hstar.A.Applications
import Hstar.Hereditary.CodeUniversal

/-!
# Closure criteria for arbitrary A generators

A applied to any generator `g` is the join of its admissible instances
`g r s`. Not every generator gives a closure: `A (K (K K)) = K`
(`TypeConstruction.Examples.a_badGenerator_not_closure`). The criterion
`TypeConstruction.isClosure_aBind_of_mixed_absorption` asks that every
admissible instance preserve binary joins. The basis of join-preserving
pairs (`aConstructor_le_of_joinPairs`) weakens that premise: instances need
only preserve joins, absorb mixed composites, and be strict at pairs whose
retraction preserves joins (`isClosure_aBind_of_joinPairs`,
`aBind_preservesJoin_of_joinPairs`, `aBind_bot_of_joinPairs`).

The weakening reaches generators that are not codes. Boxes with a closure
payload, `fun f => r o f o (c -> s)` for a closure `c`, have instances
whose payload passes through `c`. The instance at a pair preserves joins
when its retraction does, for any `c`. A at this generator is a closure
that preserves finite joins (`boxOf_isClosure`, `boxOf_preservesJoin`,
`boxOf_bot`).
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

/-- Keep the shared witness for the inner callback when bounding a
composition of two pair binders. -/
theorem aBind_comp_le_of_joinPairs (f g z : Behavior)
    (hf : ∀ r s, Algebra.Admissible r s → PreservesJoin r → PreservesJoin (app (app f r) s))
    (h : ∀ r s t u, Algebra.Admissible r s → PreservesJoin r → Algebra.Admissible t u →
      Algebra.comp (app (app f r) s) (app (app g t) u) ≤ z) :
    Algebra.comp (app aConstructor f) (app aConstructor g) ≤ z := by
  apply le_of_app_le
  intro x
  rw [Behavior.comp_apply]
  apply aConstructor_le_of_joinPairs f [app (app aConstructor g) x]
  intro r s hp hr
  simp only [applyList]
  have hb (t u : Behavior) (hq : Algebra.Admissible t u) :
      app (app (app f r) s) (app (app (app g t) u) x) ≤ app z x := by
    have := app_mono (h r s t u hp hr hq) (le_refl x)
    rwa [Behavior.comp_apply] at this
  apply (hf r s hp hr).app_le_of_trace_cover
  · exact ⟨_, hb _ _ Algebra.admissible_identity⟩
  · intro args hargs
    obtain ⟨t, u, hq, ht⟩ := (aConstructor_head_trace_iff g [x] args).mp hargs
    exact ⟨_, ht, hb t u hq⟩

/-- A is a closure at a generator with an extensive admissible instance,
whose instances at join-preserving pairs preserve binary joins and absorb
mixed composites. -/
theorem isClosure_aBind_of_joinPairs (g : Behavior)
    (he : ∃ r s, Algebra.Admissible r s ∧ Algebra.denote .identity ≤ app (app g r) s)
    (hj : ∀ r s, Algebra.Admissible r s → PreservesJoin r → PreservesJoin (app (app g r) s))
    (hm : ∀ r s t u, Algebra.Admissible r s → PreservesJoin r → Algebra.Admissible t u →
      Algebra.comp (app (app g r) s) (app (app g t) u) ≤ app aConstructor g) :
    TypeConstruction.IsClosure (app aConstructor g) := by
  have hext (x : Behavior) : x ≤ app (app aConstructor g) x := by
    obtain ⟨r, s, hp, he⟩ := he
    have h := app_mono he (le_refl x)
    rw [Behavior.identity_apply] at h
    exact h.trans (aBind_instance_le g [x] hp)
  apply TypeConstruction.isClosure_of_extensive_idempotent hext
  intro x
  apply le_antisymm ?_ (hext _)
  have hle := aBind_comp_le_of_joinPairs g g (app aConstructor g) hj hm
  simpa only [Behavior.comp_apply] using app_mono hle (le_refl x)

/-- A preserves binary joins at a generator whose instances at
join-preserving pairs preserve binary joins. -/
theorem aBind_preservesJoin_of_joinPairs (g : Behavior)
    (hj : ∀ r s, Algebra.Admissible r s → PreservesJoin r → PreservesJoin (app (app g r) s)) :
    PreservesJoin (app aConstructor g) := by
  intro x y
  apply le_antisymm ?_ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  apply aConstructor_le_of_joinPairs g [x ⊔ y]
  intro r s hp hr
  simp only [applyList]
  rw [hj r s hp hr]
  exact sup_le_sup (aBind_instance_le g [x] hp) (aBind_instance_le g [y] hp)

/-- A is strict at a generator whose instances at join-preserving pairs are
strict. -/
theorem aBind_bot_of_joinPairs (g : Behavior)
    (hb : ∀ r s, Algebra.Admissible r s → PreservesJoin r → app (app (app g r) s) ⊥ = ⊥) :
    app (app aConstructor g) ⊥ = ⊥ := by
  apply le_antisymm ?_ _root_.bot_le
  apply aConstructor_le_of_joinPairs g [⊥]
  intro r s hp hr
  simp only [applyList]
  rw [hb r s hp hr]

/-! ## Boxes with a closure payload -/

/-- The generator `fun r s => (c -> s) -> r` of boxes whose payload is cast
by `c`. -/
def boxOfGen (c : Behavior) : Behavior :=
  app (Algebra.denote .c)
    (app (app (Algebra.denote .b) (Algebra.denote .typeArrow)) (app (Algebra.denote .typeArrow) c))

theorem boxOfGen_apply (c r s : Behavior) :
    app (app (boxOfGen c) r) s = TypeConstruction.arrow (TypeConstruction.arrow c s) r := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .c)
    (Algebra.app (Algebra.app (Algebra.denote .b) (Algebra.denote .typeArrow))
      (Algebra.app (Algebra.denote .typeArrow) c))) r) s = _
  rw [Algebra.c_apply, Algebra.b_apply]
  rfl

private theorem boxOf_instance_apply (c r s f x : Behavior) :
    app (app (app (app (boxOfGen c) r) s) f) x =
      app r (app f (TypeConstruction.arrow c s |>.app x)) := by
  rw [boxOfGen_apply, TypeConstruction.arrow_apply]

private theorem boxOf_instance_preservesJoin (c r s : Behavior) (hr : PreservesJoin r) :
    PreservesJoin (app (app (boxOfGen c) r) s) := by
  intro f g
  apply ext
  intro x
  rw [sup_app, boxOf_instance_apply, boxOf_instance_apply, boxOf_instance_apply, sup_app, hr]

private theorem boxOf_comp (c : Behavior) (hc : TypeConstruction.IsClosure c)
    (r s t u : Behavior) :
    Algebra.comp (app (app (boxOfGen c) r) s) (app (app (boxOfGen c) t) u) =
      app (app (boxOfGen c) (Algebra.comp r t)) (Algebra.comp u s) := by
  apply ext
  intro f
  apply ext
  intro x
  have hs : app (TypeConstruction.arrow c u) (app (TypeConstruction.arrow c s) x) =
      app (TypeConstruction.arrow c (Algebra.comp u s)) x := by
    apply ext
    intro y
    rw [TypeConstruction.arrow_apply, TypeConstruction.arrow_apply, TypeConstruction.arrow_apply,
      Behavior.comp_apply, hc.idempotent]
  rw [Behavior.comp_apply, boxOf_instance_apply, boxOf_instance_apply, boxOf_instance_apply,
    Behavior.comp_apply, hs]

/-- Boxes whose payload is cast by a closure form a closure. -/
theorem boxOf_isClosure (c : Behavior) (hc : TypeConstruction.IsClosure c) :
    TypeConstruction.IsClosure (app aConstructor (boxOfGen c)) := by
  apply isClosure_aBind_of_joinPairs
  · refine ⟨_, _, Algebra.admissible_identity, ?_⟩
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro x
    rw [Behavior.identity_apply, boxOf_instance_apply, Behavior.identity_apply]
    apply app_mono le_rfl
    apply le_of_app_le
    intro y
    rw [TypeConstruction.arrow_apply, Behavior.identity_apply]
    exact app_mono le_rfl (hc.extensive y)
  · intro r s _ hr
    exact boxOf_instance_preservesJoin c r s hr
  · intro r s t u hp _ hq
    rw [boxOf_comp c hc]
    exact aBind_instance_le _ [] (Algebra.admissible_comp hp hq)

/-- Boxes whose payload is cast by any behavior preserve binary joins. -/
theorem boxOf_preservesJoin (c : Behavior) : PreservesJoin (app aConstructor (boxOfGen c)) :=
  aBind_preservesJoin_of_joinPairs _ fun r s _ hr => boxOf_instance_preservesJoin c r s hr

/-- Boxes whose payload is cast by any behavior are strict. -/
theorem boxOf_bot (c : Behavior) : app (app aConstructor (boxOfGen c)) ⊥ = ⊥ := by
  apply aBind_bot_of_joinPairs
  intro r s hp _
  apply ext
  intro x
  rw [boxOf_instance_apply, bot_apply, bot_apply,
    le_antisymm ((app_mono le_rfl _root_.bot_le).trans
      ((Algebra.admissible_iff _ _).mp hp ⊥)) _root_.bot_le]

end Hstar.Hereditary
