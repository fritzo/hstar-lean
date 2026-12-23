module

public import Hstar.Retraction.Fill
import Hstar.Retraction.Finite
import Hstar.Retraction.Idempotent
import Hstar.ConjugationCompleteness
import Hstar.Pair.JoinObstruction
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Monotone.Defs

/-! # No universal retraction onto the idempotents

Every definable map fixing all idempotents fails to produce an idempotent
on every sufficiently late finite unfolding of the same closed program.
-/

@[expose] public noncomputable section

namespace Hstar.Retraction

open Observation (Behavior Context)
open Observation.Behavior

theorem observe_unfold (p : Behavior) :
    app search (app (app p fill) full) ≤ ⊥ ↔
      ∀ n, app search (app (app p (unfold step n)) full) ≤ ⊥ := by
  obtain ⟨a, ha⟩ := ofCode_surjective search
  obtain ⟨b, rfl⟩ := ofCode_surjective p
  obtain ⟨c, hc⟩ := ofCode_surjective full
  rw [← ha, ← hc]
  exact fixed_context_le_iff_unfold step ⊥ (.appRight a (.appLeft (.appRight b .hole) c))

theorem unfold_mono : Monotone (unfold step) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact _root_.bot_le
  | succ n ih => exact app_mono le_rfl ih

/-- Even the inequality from the output to its square eventually fails. -/
theorem eventually_not_le_square (p : Behavior)
    (fixes : ∀ g, Algebra.comp g g = g → app p g = g) :
    ∃ n, ∀ m ≥ n, ¬ app p (unfold step m) ≤
      Algebra.comp (app p (unfold step m)) (app p (unfold step m)) := by
  have hit : ¬ app search (app (app p fill) full) ≤ ⊥ := by
    rw [fixes fill fill_comp, fill_full, search_full]
    exact fun h => identity_ne_bot (le_bot_iff.mp h)
  rw [observe_unfold] at hit
  obtain ⟨n, hn⟩ := not_forall.mp hit
  refine ⟨n, fun m hm hs => hn ?_⟩
  obtain ⟨z, hz, _, d⟩ := unfold_descent m
  let k := app p (unfold step m)
  have hb : app k full ≤ z := by
    apply d.forces (fun x y => app k x ≤ y)
    · intro g hu hg x
      exact app_mono ((app_mono le_rfl hu).trans_eq (fixes _ hg)) le_rfl
    intro x y w hxy hyw
    have h : app k x ≤ app k (app k x) :=
      (app_mono hs le_rfl).trans_eq (Behavior.comp_apply _ _ _)
    exact h.trans ((app_mono le_rfl hxy).trans hyw)
  exact (app_mono le_rfl ((app_mono (app_mono le_rfl (unfold_mono hm)) le_rfl).trans hb)).trans_eq hz

theorem no_idempotent_selector :
    ¬ ∃ p : Behavior, (∀ x, Algebra.comp (app p x) (app p x) = app p x) ∧
      ∀ x, Algebra.comp x x = x → app p x = x := by
  rintro ⟨p, h, fixes⟩
  obtain ⟨n, hn⟩ := eventually_not_le_square p fixes
  exact hn n le_rfl (h _).ge

theorem no_universal_retraction :
    ¬ ∃ p : Behavior, app p p = p ∧
      (∀ x, Algebra.comp (app p x) (app p x) = app p x) ∧
      ∀ x, Algebra.comp x x = x → app p x = x := by
  rintro ⟨p, _, h⟩
  exact no_idempotent_selector ⟨p, h⟩

end Hstar.Retraction
