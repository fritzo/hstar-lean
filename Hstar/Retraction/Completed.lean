module

public import Hstar.A.CompletedPairs
import Hstar.Retraction.Finite
import Hstar.Retraction.Idempotent
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Pair.JoinObstruction
public import Hstar.Retraction.Fill
import Hstar.Retraction.Impossible
import Hstar.Oracle.Coupled
public import Mathlib.Order.ScottContinuity
import Mathlib.Order.CompleteLattice.Basic

/-! # The obstruction persists for completed operators

The operator can be an arbitrary union of observational profiles. It
only has to fix embedded concrete idempotents. Approximation is used on
the enclosing observation, never on the hypothesis of idempotence.
-/

@[expose] public noncomputable section

namespace Hstar.Retraction

open Observation Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "trial" => fun n => embed (Behavior.unfold step n)

local notation "K" => (Algebra.denote Term.k : Behavior)

private theorem bit_empty {z : Behavior} (hz : Behavior.app search z = ⊥) : bit z ≤ ⊥ := by
  rw [search_apply, signal] at hz
  exact (Behavior.le_closure _ _).trans (le_sup_left.trans (le_sup_left.trans_eq hz))

/-- Only monotonicity and preservation of this one increasing limit are needed. -/
theorem not_le_square_of_limit (P : Completion → Completion) (mono : Monotone P)
    (limit : P (embed fill) ≤ ⨆ n, P (trial n))
    (fixes : ∀ g : Behavior, Algebra.comp g g = g → P (embed g) = embed g) :
    ∃ n, ∀ m ≥ n, ¬ P (trial m) ≤ comp (P (trial m)) (P (trial m)) := by
  have hit : ¬ ∀ n, app (app (P (trial n)) (embed full)) (embed K) ≤ BOT := by
    intro h
    have hu := app_mono (app_mono limit (le_refl (embed full))) (le_refl (embed K))
    rw [fixes fill fill_comp, app_embed, fill_full, app_embed,
      iSup_app_embed, iSup_app_embed] at hu
    have hb : bit full ≤ ⊥ := (embed_le_iff _ _).mp (hu.trans (iSup_le h))
    rw [full_eq, bit_node] at hb
    exact Behavior.identity_ne_bot (le_bot_iff.mp hb)
  obtain ⟨n, hn⟩ := not_forall.mp hit
  refine ⟨n, fun m hm hs => hn ?_⟩
  obtain ⟨z, hz, _, d⟩ := unfold_descent m
  let k := P (trial m)
  have hb : app k (embed full) ≤ embed z := by
    apply d.forces (fun x y => app k (embed x) ≤ embed y)
    · intro g hu hg x
      rw [← app_embed]
      exact app_mono ((mono ((embed_le_iff _ _).mpr hu)).trans_eq (fixes _ hg)) le_rfl
    intro x y w hxy hyw
    have h : app k (embed x) ≤ app k (app k (embed x)) :=
      (app_mono hs le_rfl).trans_eq (Completion.comp_apply _ _ _)
    exact h.trans ((app_mono le_rfl hxy).trans hyw)
  have he : trial n ≤ trial m := (embed_le_iff _ _).mpr (unfold_mono hm)
  refine (app_mono ((app_mono (mono he) le_rfl).trans hb) le_rfl).trans ?_
  rw [app_embed, embed_le_iff]
  exact bit_empty hz

theorem completed_eventually_not_le_square (p : Completion)
    (fixes : ∀ g : Behavior, Algebra.comp g g = g → app p (embed g) = embed g) :
    ∃ n, ∀ m ≥ n, ¬ app p (trial m) ≤ comp (app p (trial m)) (app p (trial m)) := by
  apply not_le_square_of_limit (app p) (fun _ _ h => app_mono le_rfl h) _ fixes
  rw [app_left]
  refine iSup_le fun b => ?_
  exact (embed_app_le_iSup unfold_mono.directed_le b.val (embed_fixed step).le).trans
    (iSup_le fun n => le_iSup_of_le n (embed_app_le b.property le_rfl))

theorem no_scottContinuous_selector :
    ¬ ∃ P : Completion → Completion, ScottContinuous P ∧
      (∀ x, comp (P x) (P x) = P x) ∧
      ∀ g : Behavior, Algebra.comp g g = g → P (embed g) = embed g := by
  rintro ⟨P, hc, idem, fixes⟩
  have hm : Monotone trial := fun _ _ h => (embed_le_iff _ _).mpr (unfold_mono h)
  have hl : IsLUB (Set.range trial) (embed fill) := by
    rw [fill, embed_fixed]
    exact isLUB_iSup
  have he : P (embed fill) ≤ ⨆ n, P (trial n) := by
    apply (hc (Set.range_nonempty _) hm.directed_le.directedOn_range hl).2
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact le_iSup (fun n => P (trial n)) n
  obtain ⟨n, hn⟩ := not_le_square_of_limit P hc.monotone he fixes
  exact hn n le_rfl (idem _).ge

theorem no_completed_idempotent_selector :
    ¬ ∃ p : Completion, (∀ x, comp (app p x) (app p x) = app p x) ∧
      ∀ x, comp x x = x → app p x = x := by
  rintro ⟨p, idem, fixes⟩
  have hf (g : Behavior) (hg : Algebra.comp g g = g) : app p (embed g) = embed g := by
    apply fixes
    approximate_completion
    exact hg
  obtain ⟨n, hn⟩ := completed_eventually_not_le_square p hf
  exact hn n le_rfl (idem _).ge

end Hstar.Retraction
