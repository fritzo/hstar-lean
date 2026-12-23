module

public import Hstar.Retraction.Fill
import Hstar.Div
import Mathlib.Order.BoundedOrder.Lattice

/-! # Finite descent forced by idempotent upper bounds

Each step from a to b supplies a test which fails at a and bounds the
function by b whenever the test fails on a safe input. The corresponding
two-valued upper bound is idempotent. Consequently a monotone map fixing
idempotents must respect these steps. If its output is itself idempotent,
all steps in a finite chain apply to the same output.
-/

@[expose] public noncomputable section

namespace Hstar.Retraction

open Observation (Behavior)
open Observation.Behavior ClosedLambda

local notation "TOP" => (Top.top : Behavior)
local notation "J" => (Algebra.denote Term.j : Behavior)

inductive Descent (f : Behavior) : Behavior → Behavior → Prop where
  | single {a b : Behavior} (ha : Safe a) (hle : b ≤ a) (q : Behavior) (hq : app q a = ⊥)
      (bound : ∀ x, Safe x → app q x = ⊥ → app f x ≤ b) : Descent f a b
  | trans {a b c : Behavior} : Descent f a b → Descent f b c → Descent f a c

private def guard (q b : Behavior) := lam1 (cst J ⋆ cst b ⋆
  (cst div ⋆ (cst J ⋆ (cst search ⋆ v0 ⋆ cst ⊥) ⋆ (cst q ⋆ v0))))

private theorem guard_apply (q b x : Behavior) :
    app (guard q b) x = b ⊔ app div (app (app search x) ⊥ ⊔ app q x) := by
  unfold guard
  beta

private theorem guard_off {q x : Behavior} (b : Behavior) (h : Safe x) (e : app q x = ⊥) :
    app (guard q b) x = b := by
  rw [guard_apply, (safe_iff _).mp h, e, sup_idem, div_bot, sup_bot_eq]

private theorem guard_cases (q b x : Behavior) :
    (Safe x ∧ app q x = ⊥) ∨ app (guard q b) x = TOP := by
  rw [guard_apply]
  rcases div_range (app (app search x) ⊥ ⊔ app q x) with h | h
  · have hl := (le_div _).trans_eq h
    exact .inl ⟨(safe_iff _).mpr (le_bot_iff.mp (le_sup_left.trans hl)),
      le_bot_iff.mp (le_sup_right.trans hl)⟩
  · exact .inr (by rw [h, sup_top_eq])

private theorem guard_comp {q b : Behavior} (h : Safe b) (e : app q b = ⊥) :
    Algebra.comp (guard q b) (guard q b) = guard q b := by
  apply Algebra.ext
  intro x
  change app (Algebra.comp (guard q b) (guard q b)) x = app (guard q b) x
  rw [Behavior.comp_apply]
  rcases guard_cases q b x with ⟨hx, he⟩ | ht
  · rw [guard_off _ hx he, guard_off _ h e]
  · rw [ht]
    exact _root_.le_top.antisymm (ht.ge.trans (app_mono le_rfl _root_.le_top))

/-- Every step is forced by an idempotent upper bound. A transitive
relation containing these bounds therefore contains the entire descent. -/
theorem Descent.forces {f a b : Behavior} (d : Descent f a b) (P : Behavior → Behavior → Prop)
    (single : ∀ g, f ≤ g → Algebra.comp g g = g → ∀ x, P x (app g x))
    (chain : ∀ x y z, P x y → P y z → P x z) : P a b := by
  induction d with
  | @single a b ha hle q hq bound =>
    have hb : Safe b := (app_mono le_rfl hle).trans ha
    have he := le_bot_iff.mp ((app_mono (le_refl q) hle).trans_eq hq)
    have hu : f ≤ guard q b := by
      apply Algebra.le_of_app_le
      intro x
      rcases guard_cases q b x with ⟨hx, hy⟩ | ht
      · exact (bound x hx hy).trans_eq (guard_off b hx hy).symm
      · exact _root_.le_top.trans_eq ht.symm
    simpa only [guard_off b ha hq] using single _ hu (guard_comp hb he) a
  | trans _ _ ih jh => exact chain _ _ _ ih jh

end Hstar.Retraction
