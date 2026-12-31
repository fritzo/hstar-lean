module

public import Hstar.Oracle.ObservedStep
public import Hstar.Oracle.OrbitObservers
import Hstar.Oracle.CompletedInduction
import Hstar.Oracle.CompletedOrder

/-! # Comparing all finite paths with admissible action labels -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local notation "I" => Term.identity
local notation "C" => Term.c

namespace Restricted
open TraceTest (Observes pair_le)

inductive Reach (A : Set Completion) (d x : Completion) : Completion → Prop where
  | start : Reach A d x x
  | more {a z} : a ∈ A → Reach A d x z → Reach A d x (d •ₐ a •ₐ z)

variable {A : Set Completion} {r d x f g : Completion}

theorem one (h : Observes A r) :
    record r d f •ₐ x ≤ record r d g •ₐ x ↔
      f •ₐ x ≤ g •ₐ x ∧ ∀ a ∈ A, record r d f •ₐ (d •ₐ a •ₐ x) ≤ record r d g •ₐ (d •ₐ a •ₐ x) := by
  rw [unroll,unroll,pair_le,h _ _]
  simp only [action]

theorem induction (h : Observes A r) {D : Completion → Prop}
    (i : D x) (o : ∀ t, D t → f •ₐ t ≤ g •ₐ t)
    (m : ∀ a ∈ A, ∀ t, D t → D (d •ₐ a •ₐ t)) :
    record r d f •ₐ x ≤ record r d g •ₐ x := by
  have e (u z : Completion) : value C •ₐ value I •ₐ u •ₐ z = z •ₐ u := by
    unfold value
    rw [tran_apply,identity_apply]
  conv => lhs; rw [← e,record]
  apply app_Y_le
  intro n
  rw [e]
  induction n generalizing x with
  | zero => rw [iter,bot_apply]; exact embed_bot_le _
  | succ n ih =>
    rw [iter,step_at,unroll,pair_le,h _ _]
    exact ⟨o x i,fun a k => by rw [action,action]; exact ih (m a k x i)⟩

theorem compare (h : Observes A r) :
    record r d f •ₐ x ≤ record r d g •ₐ x ↔
      ∀ z, Reach A d x z → f •ₐ z ≤ g •ₐ z := by
  constructor
  · intro k z u
    have v : record r d f •ₐ z ≤ record r d g •ₐ z := by
      induction u with
      | start => exact k
      | more j _ ih => exact (one h).mp ih |>.2 _ j
    exact ((one h).mp v).1
  intro k
  exact induction h (Reach.start (A := A) (d := d) (x := x)) k
    (fun _ j _ v => .more j v)

theorem observer {a : Term} (h : Observes A (value a)) (t z : Term) :
    Observes {u | Reach A (value t) (value z) u} (value (key a t z)) := by
  intro p q
  rw [run,run,compare h]
  rfl

end Restricted

end Hstar.Observation.Completion.ScottData
