module

public import Hstar.Retraction.Fill
import Mathlib.Order.BoundedOrder.Lattice
import Hstar.Semi

/-! # The strict initial segment operation is idempotent -/

@[expose] public noncomputable section

namespace Hstar.Retraction

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

theorem safe_fill {x : Behavior} (h : Safe x) : Safe (app fill x) :=
  (app_mono le_rfl (fill_le_full h)).trans_eq search_full

theorem right_fill {x : Behavior} (h : Safe x) :
    right (app fill x) = app fill (right x) := by
  rw [fill_safe h, right_node]

theorem left_fill_off {x : Behavior} (h : Safe x) (e : signal x = ⊥) :
    left (app fill x) = app fill (left x) := by
  rw [fill_safe h, left_node, e, bot_apply, bot_sup_eq]

theorem left_fill_on {x : Behavior} (h : Safe x) (e : signal x = I) :
    left (app fill x) = full := by
  rw [fill_safe h, left_node, e, Behavior.identity_apply, sup_eq_left.mpr (fill_le_full h.split.2.1)]

theorem off_right {x : Behavior} (e : signal x = ⊥) : app search (right x) = ⊥ :=
  le_bot_iff.mp (le_sup_right.trans_eq e)

theorem search_fill {x : Behavior} (h : Safe x) : app search (app fill x) = app search x := by
  apply le_antisymm
  · apply (fixed_app_le_iff_unfold _ _ _).mpr
    intro n
    induction n generalizing x with
    | zero => exact (bot_apply _).trans_le _root_.bot_le
    | succ n ih =>
      rcases signal_cases h with e | e
      · have hb : bit (app fill x) = ⊥ := by rw [fill_safe h, bit_node, off_right e]
        rw [unfold, searchStep_apply, left_fill_off h e, right_fill h, mark, hb,
          semiCandidate_bot, bot_sup_eq]
        exact sup_le ((ih h.split.2.2).trans (by rw [off_right e]; exact _root_.bot_le))
          ((ih h.split.2.1).trans (by rw [search_apply x]; exact le_sup_right))
      · exact (app_mono (unfold_le_fixed _ _) le_rfl).trans ((safe_fill h).trans
          (by rw [search_apply x, e]; exact le_sup_left))
  · apply (fixed_app_le_iff_unfold _ _ _).mpr
    intro n
    induction n generalizing x with
    | zero => exact (bot_apply _).trans_le _root_.bot_le
    | succ n ih =>
      have hl : app search (left (app fill x)) ≤ app search (app fill x) :=
        (le_sup_right.trans_eq (search_apply _).symm)
      rcases signal_cases h with e | e
      · rw [left_fill_off h e] at hl
        rw [unfold, searchStep_apply]
        have hs : mark x ⊔ app (unfold searchStep n) (right x) ≤ ⊥ :=
          (sup_le_sup le_rfl (app_mono (unfold_le_fixed _ _) le_rfl)).trans_eq e
        exact sup_le (hs.trans _root_.bot_le) ((ih h.split.2.1).trans hl)
      · rw [left_fill_on h e, search_full] at hl
        exact (app_mono (unfold_le_fixed _ _) le_rfl).trans (h.trans hl)

theorem signal_fill {x : Behavior} (h : Safe x) :
    signal (app fill x) = app search (right x) := by
  have hb : bit (app fill x) = app search (right x) := by rw [fill_safe h, bit_node]
  rw [signal, mark, hb, right_fill h, search_fill h.split.2.2]
  have he := (semiCandidate_fixed_iff _).mpr (search_range (right x))
  rw [he, sup_idem]

private theorem fill_twice {x : Behavior} (h : Safe x) :
    app fill (app fill x) = node (app search (right x))
      (app (signal x) full ⊔ app fill (app fill (left x))) (app fill (app fill (right x))) := by
  rw [fill_safe (safe_fill h), signal_fill h, right_fill h, search_fill h.split.2.2]
  rcases signal_cases h with e | e
  · rw [left_fill_off h e, off_right e, e]
  · rw [left_fill_on h e, fill_full, e, Behavior.identity_apply,
      sup_eq_right.mpr ((app_mono h.split.2.2 le_rfl).trans_eq (Behavior.identity_apply _)),
      sup_eq_left.mpr (fill_le_full (safe_fill h.split.2.1))]

theorem fill_idempotent (x : Behavior) : app fill (app fill x) = app fill x := by
  by_cases h : Safe x
  · apply le_antisymm
    · apply (fixed_app_le_iff_unfold _ _ _).mpr
      intro n
      induction n generalizing x with
      | zero => exact (bot_apply _).trans_le _root_.bot_le
      | succ n ih =>
        rw [unfold, step_safe _ (safe_fill h), signal_fill h, right_fill h, search_fill h.split.2.2]
        conv_rhs => rw [fill_safe h]
        refine node_mono le_rfl ?_ (ih _ h.split.2.2)
        rcases signal_cases h with e | e
        · rw [left_fill_off h e, off_right e, e]
          exact sup_le_sup le_rfl (ih _ h.split.2.1)
        · rw [left_fill_on h e, e, Behavior.identity_apply]
          exact sup_le (((app_mono h.split.2.2 le_rfl).trans_eq (Behavior.identity_apply _)).trans
            le_sup_left) (((app_mono (unfold_le_fixed _ _) le_rfl).trans_eq fill_full).trans le_sup_left)
    · apply (fixed_app_le_iff_unfold _ _ _).mpr
      intro n
      induction n generalizing x with
      | zero => exact (bot_apply _).trans_le _root_.bot_le
      | succ n ih =>
        rw [unfold, step_safe _ h, fill_twice h]
        exact node_mono le_rfl (sup_le_sup le_rfl (ih _ h.split.2.1)) (ih _ h.split.2.2)
  · rw [fill_error h]
    exact fill_error (by rw [safe_iff, search_top, top_apply]; exact _root_.top_ne_bot)

theorem fill_comp : Algebra.comp fill fill = fill :=
  Algebra.ext fun x => (Behavior.comp_apply _ _ _).trans (fill_idempotent x)

end Hstar.Retraction
