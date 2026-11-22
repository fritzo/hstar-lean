module

public import Hstar.FixedPointApproximation
public import Hstar.DefinableClosure
public import Mathlib.Logic.Function.Iterate

/-! Seeded unfolding and static parameters for the operational least fixed point. -/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem iterate_seed_le_fixed (g s : Behavior) (hs : s ≤ fixed g) (n : Nat) :
    (app g)^[n] s ≤ fixed g := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (app_mono le_rfl ih).trans_eq (fixed_unfold g).symm

theorem fixed_eq_of_iterate_stable (g s : Behavior) (n : Nat) (hs : s ≤ fixed g)
    (h : (app g)^[n + 1] s = (app g)^[n] s) :
    fixed g = (app g)^[n] s := by
  rw [Function.iterate_succ_apply'] at h
  exact (fixed_le h.le).antisymm (iterate_seed_le_fixed g s hs n)

theorem le_fixed_of_forall_le (g b : Behavior) (h : ∀ z, b ≤ app g z) : b ≤ fixed g :=
  (h (fixed g)).trans_eq (fixed_unfold g).symm

theorem unfold_le_iterate_seed (g s : Behavior) (n : Nat) :
    unfold g n ≤ (app g)^[n] s := by
  induction n with
  | zero => exact _root_.bot_le
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact app_mono le_rfl ih

theorem fixed_isLUB_iterate_seed (g s : Behavior) (hs : s ≤ fixed g) :
    IsLUB (Set.range (fun n => (app g)^[n] s)) (fixed g) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact iterate_seed_le_fixed g s hs n
  · intro z hz
    exact (fixed_le_iff_unfold g z).mpr (fun n => (unfold_le_iterate_seed g s n).trans (hz ⟨n, rfl⟩))

/-- S C f x computes C x (f x), so recursion leaves x unchanged. -/
theorem fixed_static_argument (C x : Behavior) :
    app (fixed (app (Algebra.denote .s) C)) x = fixed (app C x) := by
  let g := app (Algebra.denote .s) C
  let h := app (Algebra.denote .b) (Algebra.denote .leastFixedPoint)
  let k := app h C
  have hk (x : Behavior) : app k x = fixed (app C x) :=
    (Algebra.b_apply _ _ _).trans (leastFixedPoint_apply _)
  apply le_antisymm
  · rw [← hk x]
    apply app_mono _ le_rfl
    apply fixed_le
    apply le_of_app_le
    intro y
    rw [show app (app (app (Algebra.denote .s) C) k) y = app (app C y) (app k y)
      from Algebra.s_apply _ _ _, hk, ← fixed_unfold]
  · apply fixed_le
    conv_rhs => rw [fixed_unfold g]
    rw [show app (app g (fixed g)) x = app (app C x) (app (fixed g) x)
      from Algebra.s_apply _ _ _]

/-- Build the closure step from the fixed argument x before taking the
least fixed point. The exchange combinator puts J x before a in B. -/
def closureStaticStep (a : Behavior) : Behavior :=
  app (app (Algebra.denote .b) (app (app (Algebra.denote .c) (Algebra.denote .b)) a))
    (Algebra.denote .j)

theorem closureStaticStep_apply (a x : Behavior) : app (closureStaticStep a) x = closureBody a x := by
  unfold closureStaticStep closureBody
  rw [show app (app (app (Algebra.denote .b) _) _) x = _ from Algebra.b_apply _ _ _]
  exact Algebra.c_apply _ _ _

theorem closure_eq_fixed_static (a : Behavior) :
    closure a = fixed (app (Algebra.denote .s) (closureStaticStep a)) := by
  apply ext
  intro x
  rw [fixed_static_argument, closureStaticStep_apply, closure_apply]

/-- Stabilization at the seed x in the corrected closure recursion. -/
theorem closure_eq_of_step_stable (a x : Behavior) (h : x ⊔ app a x = x) :
    app (closure a) x = x :=
  (closure_eq_iff a x).mpr (le_sup_right.trans_eq h)

/-- One accumulated orbit step preserves the closure, even when a is not additive. -/
theorem closure_accumulate_seed (a x : Behavior) :
    app (closure a) (x ⊔ app a x) = app (closure a) x := by
  apply le_antisymm
  · exact closure_le a
      (sup_le (le_closure a x) ((app_mono le_rfl (le_closure a x)).trans (map_closure_le a x)))
      (map_closure_le a x)
  · exact app_mono le_rfl le_sup_left

/-- The orbit step used by a reducer: expose x and keep accumulating. -/
theorem closure_expose_seed (a x : Behavior) :
    app (closure a) x = x ⊔ app (closure a) (x ⊔ app a x) := by
  rw [closure_accumulate_seed]
  exact (sup_eq_right.mpr (le_closure a x)).symm

/-- A seed below a fixed point may be added to its step function. -/
theorem fixed_eq_of_seeded_step (g g' s : Behavior) (hs : s ≤ fixed g)
    (hg : ∀ z, app g' z = s ⊔ app g z) : fixed g' = fixed g := by
  apply le_antisymm
  · apply fixed_le
    rw [hg]
    exact sup_le hs (fixed_unfold g).symm.le
  · apply fixed_le
    have hle : app g (fixed g') ≤ s ⊔ app g (fixed g') := le_sup_right
    rw [← hg] at hle
    exact hle.trans (fixed_unfold g').symm.le

end Hstar.Observation.Behavior

namespace Hstar.Observation

open Behavior

private theorem ofCode_iterate_seed (g seed : Code) (n : Nat) :
    ofCode ((Code.app g)^[n] seed) = (Behavior.app (ofCode g))^[n] (ofCode seed) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- Every successful context finds a finite unfolding from any seed below
the fixed point. Any observation of such an unfolding also observes the fixed point. -/
theorem fixed_context_iff_iterate_seed (g seed : Code) (hs : Less seed (.fixed g)) (c : Context) :
    Converges (c.fill (.fixed g)) ↔ ∃ n, Converges (c.fill ((Code.app g)^[n] seed)) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (fixed_context_iff g c).mp h
    refine ⟨n, ?_⟩
    have hle := unfold_le_iterate_seed (ofCode g) (ofCode seed) n
    rw [unfold_ofCode, ← ofCode_iterate_seed, ofCode_le] at hle
    exact hle c hn
  · rintro ⟨n, hn⟩
    have hle := iterate_seed_le_fixed (ofCode g) (ofCode seed) hs n
    rw [← ofCode_iterate_seed, fixed_ofCode, ofCode_le] at hle
    exact hle c hn

end Hstar.Observation
