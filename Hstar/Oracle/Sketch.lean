module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.DataConstructors
public import Hstar.ClosedLambda
public import Hstar.A.CompletedPairs
public import Hstar.TypeIntersection
import Hstar.Oracle.CompletedClosure

/-! # Completing a proof field by a closure -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda
local notation "K" => embed (Algebra.denote Term.k)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "BOT" => embed (⊥ : Behavior)

def update := lam2 (cst (Algebra.denote .pair) ⋆ (v0 ⋆ cst (Algebra.denote .k)) ⋆
  (v1 ⋆ (v0 ⋆ cst (Algebra.denote .k))))

def sketch (o : Completion) := app V (app (embed update) o)

theorem sketch_fixed (o : Completion) : app V (sketch o) = sketch o :=
  closure_of_extensive (le_closure _) fun _ => (closure_fixed (map_closure_le _ _)).le

theorem update_pair (o c a : Completion) :
    app (app (embed update) o) (pair c a) = pair c (app o c) := by
  have h (z : Completion) : app (app (embed update) o) z =
      pair (app z K) (app o (app z K)) := by
    unfold pair
    approximate_completion
    unfold update
    beta
  have hk : app (pair c a) K = c := by
    unfold pair
    approximate_completion
    exact (Algebra.pair_apply _ _ _).trans (Algebra.k_apply _ _)
  rw [h, hk]

theorem pair_mono_right (c : Completion) {x y : Completion} (h : x ≤ y) :
    pair c x ≤ pair c y := app_mono le_rfl h

theorem sketch_apply (o c : Completion) :
    app (sketch o) (pair c BOT) = pair c (app o c) := by
  apply le_antisymm (closure_le (pair_mono_right _ (embed_bot_le _)) (update_pair _ _ _).le)
  rw [← update_pair o c BOT]
  exact (app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _)

theorem sketch_read (o c : Completion) :
    app (app (sketch o) (pair c BOT)) (embed Behavior.falseSelector) = app o c := by
  rw [sketch_apply]
  generalize app o c = a
  unfold pair
  approximate_completion
  exact (Algebra.pair_apply _ _ _).trans (Behavior.falseSelector_apply _ _)

theorem sketch_le_iff (o u : Completion) : sketch o ≤ sketch u ↔ o ≤ u := by
  refine ⟨fun h => le_of_app_le fun c => ?_, fun h => app_mono le_rfl (app_mono le_rfl h)⟩
  rw [← sketch_read o c, ← sketch_read u c]
  exact app_mono (app_mono h le_rfl) le_rfl

theorem sketch_intersection (o u c : Completion) (h : app o c ≤ app u c) :
    app (app (app P (sketch o)) (sketch u)) (pair c BOT) = pair c (app u c) := by
  rw [intersection_apply]
  apply le_antisymm
  · apply closure_le (pair_mono_right _ (embed_bot_le _))
    rw [sup_app]
    exact sup_le (closure_le le_rfl ((update_pair _ _ _).le.trans (pair_mono_right _ h)))
      (closure_le le_rfl (update_pair _ _ _).le)
  · rw [← sketch_apply]
    exact (app_mono le_sup_right (le_closure _ _)).trans (map_closure_le _ _)

end Hstar.Observation.Completion
