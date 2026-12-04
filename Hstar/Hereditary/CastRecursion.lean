module

public import Hstar.Hereditary.NestedClosure
import Hstar.SeededFixedPoint

/-!
# Recursive casts without V

The recursive closure `closedFixedPoint F = Y (V o F)` applies V at every
unfolding, and V is an infinite join. When `F` sends closures to closures,
V can be replaced by a join with I:

```text
closedFixedPoint F = Y (fun t => I | F t)
```

(`closedFixedPoint_eq_fixed_seedStep`). Both least fixed points are the
join of their iterates from the seed I (`fixed_isLUB_iterate_seed`), and
from I both steps compute the same chain `F^n I` of closures, since a
closure is fixed by V and lies above I. So the least fixed point of
`fun t => I | F t` is a closure and a fixed point of `F`
(`fixed_seedStep_isClosure`, `fixed_seedStep_unfold`).

The seed matters. Without the join, `Y F` can fall below every closure:
`Y I = BOT` while the least closure is I (`raw_fixedPoint_identity`).

Every step built by A from cast generators preserves closures, with the
recursive variable at any polarity, so these recursive casts need no V
(`castGen_recursion`, `castGenN_recursion`). For example a recursive box
`mu X. BOX_OF X` is `Y (fun t => I | A (boxOfGen t))`
(`boxOf_recursion`).
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior
open TypeConstruction

/-- The step `fun t => I | F t`. -/
def seedStep (F : Behavior) : Behavior :=
  app (app (Algebra.denote .b) (app (Algebra.denote .j) (Algebra.denote .identity))) F

theorem seedStep_apply (F t : Behavior) :
    app (seedStep F) t = Algebra.denote .identity ⊔ app F t := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b)
    (Algebra.app (Algebra.denote .j) (Algebra.denote .identity))) F) t = _
  rw [Algebra.b_apply, Algebra.j_apply]
  rfl

section

variable (F : Behavior) (hF : ∀ t, IsClosure t → IsClosure (app F t))
include hF

private theorem iterate_isClosure (n : Nat) : IsClosure ((app F)^[n] (Algebra.denote .identity)) := by
  induction n with
  | zero => exact isClosure_identity
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hF _ ih

private theorem iterate_closure_step (n : Nat) :
    (app (Algebra.comp (Algebra.denote .closure) F))^[n] (Algebra.denote .identity) =
      (app F)^[n] (Algebra.denote .identity) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Behavior.comp_apply]
    exact hF _ (iterate_isClosure F hF n)

private theorem iterate_seedStep (n : Nat) :
    (app (seedStep F))^[n] (Algebra.denote .identity) = (app F)^[n] (Algebra.denote .identity) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, seedStep_apply]
    exact sup_eq_right.mpr (hF _ (iterate_isClosure F hF n)).identity_le

/-- When `F` preserves closures, the recursive closure needs no V: a join
with I suffices. -/
theorem closedFixedPoint_eq_fixed_seedStep :
    closedFixedPoint F = fixed (seedStep F) := by
  have h1 := fixed_isLUB_iterate_seed (Algebra.comp (Algebra.denote .closure) F)
    (Algebra.denote .identity) (isClosure_closedFixedPoint F).identity_le
  have h2 := fixed_isLUB_iterate_seed (seedStep F) (Algebra.denote .identity)
    (le_fixed_of_forall_le _ _ fun z => by rw [seedStep_apply]; exact le_sup_left)
  simp only [iterate_closure_step F hF, iterate_seedStep F hF] at h1 h2
  exact h1.unique h2

theorem fixed_seedStep_isClosure : IsClosure (fixed (seedStep F)) := by
  rw [← closedFixedPoint_eq_fixed_seedStep F hF]
  exact isClosure_closedFixedPoint F

theorem fixed_seedStep_unfold : fixed (seedStep F) = app F (fixed (seedStep F)) := by
  rw [← closedFixedPoint_eq_fixed_seedStep F hF]
  exact closedFixedPoint_unfold_of_preserves F hF

end

/-- Recursive casts whose step is A at a cast generator need no V. -/
theorem castGen_recursion (F : Behavior)
    (hF : ∀ t, IsClosure t → ∃ g, CastGen g ∧ app F t = app aConstructor g) :
    closedFixedPoint F = fixed (seedStep F) ∧ IsClosure (fixed (seedStep F)) ∧
      fixed (seedStep F) = app F (fixed (seedStep F)) := by
  have hc (t : Behavior) (ht : IsClosure t) : IsClosure (app F t) := by
    obtain ⟨g, hg, he⟩ := hF t ht
    rw [he]
    exact hg.isClosure
  exact ⟨closedFixedPoint_eq_fixed_seedStep F hc, fixed_seedStep_isClosure F hc,
    fixed_seedStep_unfold F hc⟩

/-- Recursive casts whose step is nested A at a cast generator with several
atoms need no V. -/
theorem castGenN_recursion (n : Nat) (F : Behavior)
    (hF : ∀ t, IsClosure t → ∃ g, CastGenN n g ∧ app F t = app (nestA n) g) :
    closedFixedPoint F = fixed (seedStep F) ∧ IsClosure (fixed (seedStep F)) ∧
      fixed (seedStep F) = app F (fixed (seedStep F)) := by
  have hc (t : Behavior) (ht : IsClosure t) : IsClosure (app F t) := by
    obtain ⟨g, hg, he⟩ := hF t ht
    rw [he]
    exact hg.isClosure
  exact ⟨closedFixedPoint_eq_fixed_seedStep F hc, fixed_seedStep_isClosure F hc,
    fixed_seedStep_unfold F hc⟩

/-- The step `fun t => A (boxOfGen t)`. -/
def boxOfStep : Behavior :=
  app (app (Algebra.denote .b) aConstructor)
    (app (app (Algebra.denote .b) (Algebra.denote .c))
      (app (app (Algebra.denote .b) (app (Algebra.denote .b) (Algebra.denote .typeArrow)))
        (Algebra.denote .typeArrow)))

theorem boxOfStep_apply (t : Behavior) : app boxOfStep t = app aConstructor (boxOfGen t) := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b) aConstructor)
    (Algebra.app (Algebra.app (Algebra.denote .b) (Algebra.denote .c))
      (Algebra.app (Algebra.app (Algebra.denote .b)
        (Algebra.app (Algebra.denote .b) (Algebra.denote .typeArrow)))
        (Algebra.denote .typeArrow)))) t = _
  rw [Algebra.b_apply, Algebra.b_apply, Algebra.b_apply]
  rfl

/-- The recursive box `mu X. BOX_OF X` needs no V. -/
theorem boxOf_recursion :
    closedFixedPoint boxOfStep = fixed (seedStep boxOfStep) ∧
      IsClosure (fixed (seedStep boxOfStep)) ∧
      fixed (seedStep boxOfStep) = app aConstructor (boxOfGen (fixed (seedStep boxOfStep))) := by
  obtain ⟨h1, h2, h3⟩ := castGen_recursion boxOfStep fun t ht =>
    ⟨boxOfGen t, boxOf_castGen t ht, boxOfStep_apply t⟩
  exact ⟨h1, h2, h3.trans (boxOfStep_apply _)⟩

end Hstar.Hereditary
