module

public import Hstar.Bohm.TopSubstitution
public import Hstar.ExactCallbacks
import Hstar.CallbackObservations
import Hstar.ExactStrictness

/-!
# A reduced exact reconstruction obligation

Root binders, joins, constants, section heads, and DIV-visible retraction
heads admit reconstruction. The only remaining premise is a retraction
head whose first argument is BOT at DIV/BOT. Arity clashes and exact
cancellation prove several subcases of that premise.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem exactMayCovered_lam {b : Bohm 3}
    (h : ExactMayCovered (fun r s => b.substTop.denote (pairEnv r s))) :
    ExactMayCovered (fun r s => (Bohm.lam b).denote (pairEnv r s)) := by
  intro r s hadm hobs
  have hp := app_top_ne_bot hobs
  rw [Bohm.denote_lam_apply, ← Bohm.denote_substTop] at hp
  obtain ⟨p, hgen, he, hh⟩ := h r s hadm hp
  refine ⟨p, hgen, he, ?_⟩
  intro hb
  change (Bohm.lam b).denote (pairEnv p.1 p.2) = ⊥ at hb
  apply hh
  change b.substTop.denote (pairEnv p.1 p.2) = ⊥
  rw [Bohm.denote_substTop, ← Bohm.denote_lam_apply, hb, bot_apply]

theorem exactMayCovered_kon {b : Bohm 2}
    (h : ExactMayCovered (fun r s => b.denote (pairEnv r s))) :
    ExactMayCovered (fun r s => (Bohm.kon b).denote (pairEnv r s)) := by
  intro r s hadm hobs
  have hp := app_top_ne_bot hobs
  rw [Bohm.denote_kon_apply] at hp
  obtain ⟨p, hgen, he, hh⟩ := h r s hadm hp
  refine ⟨p, hgen, he, ?_⟩
  intro hb
  change (Bohm.kon b).denote (pairEnv p.1 p.2) = ⊥ at hb
  apply hh
  change b.denote (pairEnv p.1 p.2) = ⊥
  rw [← Bohm.denote_kon_apply _ _ ⊤, hb, bot_apply]

/-- The balanced head redex with no pending outer arguments reduces to its child. -/
theorem exactMayCovered_roundtrip {b : Bohm 2}
    (h : ExactMayCovered (fun r s => b.denote (pairEnv r s))) :
    ExactMayCovered (fun r s =>
      (Bohm.head 1 (.cons (.head 0 (.cons b .nil)) .nil)).denote (pairEnv r s)) := by
  have hh := ExactMayCovered.cancel (c := fun _ _ x => x) (fun _ _ => monotone_id) h
  simpa only [Bohm.denote_head_values, BohmArgs.values, applyList, pairEnv_zero, pairEnv_one] using hh

def ResidualHeadExactReconstruction : Prop := ∀ (b : Bohm 2) (bs : BohmArgs 2),
  b.denote (pairEnv div ⊥) = ⊥ →
    ExactMayCovered (fun r s => (Bohm.head 1 (.cons b bs)).denote (pairEnv r s))

theorem exact_callbacks_of_residual_heads (h : ResidualHeadExactReconstruction) :
    ∀ b : Bohm 2, ExactMayCovered (fun r s => b.denote (pairEnv r s)) := by
  suffices hall : ∀ fuel (b : Bohm 2), b.weight ≤ fuel →
      ExactMayCovered (fun r s => b.denote (pairEnv r s)) from fun b => hall b.weight b le_rfl
  intro fuel
  induction fuel with
  | zero => intro b hb; have hp := b.weight_pos; omega
  | succ fuel ih =>
    intro b hb
    cases b with
    | bot => simpa only [Bohm.denote_bot] using ExactMayCovered.constant (⊥ : Behavior)
    | top => simpa only [Bohm.denote_top] using ExactMayCovered.constant (⊤ : Behavior)
    | join a b =>
      have ha := ih a (by change a.weight + b.weight + 1 ≤ fuel + 1 at hb; omega)
      have hbb := ih b (by change a.weight + b.weight + 1 ≤ fuel + 1 at hb; omega)
      simpa only [Bohm.denote_join] using ExactMayCovered.join ha hbb
    | lam b =>
      apply exactMayCovered_lam
      apply ih b.substTop
      have hw := b.substTop_weight
      change b.weight + 1 ≤ fuel + 1 at hb
      omega
    | kon b =>
      exact exactMayCovered_kon (ih b (by change b.weight + 1 ≤ fuel + 1 at hb; omega))
    | head v bs =>
      cases v using Fin.cases with
      | zero => exact exactMayCovered_section_head bs
      | succ v =>
        have hv : v = 0 := Subsingleton.elim _ _
        subst v
        cases bs with
        | nil => exact exactMayCovered_retraction_value
        | cons b bs =>
          by_cases hb : b.denote (pairEnv div ⊥) = ⊥
          · exact h b bs hb
          · exact exactMayCovered_retraction_head bs hb

end Behavior

theorem Completion.ADefinable_of_residual_heads
    (h : Behavior.ResidualHeadExactReconstruction) : Completion.ADefinable :=
  Completion.ADefinable_of_exact_callbacks (Behavior.exact_callbacks_of_residual_heads h)

end Hstar.Observation
