module

import Hstar.GenericABind.Complete
public import Hstar.GenericABind.ProbePlan
import Hstar.GenericABind.Approximation

/-! The admissible-pair supremum has a dense family of exact packed pairs.
Dominance and finite replay establish this before choosing a representative
for the supremum. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code Completion)
open Observation.Behavior

theorem term_arguments (args : List Code) :
    ∃ xs : List Term, xs.map (Algebra.denote : Term → Behavior) = args.map ofCode := by
  induction args with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨t, ht⟩ := exists_term (ofCode x)
    obtain ⟨ts, hts⟩ := ih
    exact ⟨t :: ts, by simp only [List.map_cons, ht, hts]⟩

private theorem planned_pair_covers_trace [Packing] {args : List Code} (h : args ∈ Completion.A.carrier) :
    ∃ (n : Nat) (tests : List Behavior), 0 < n ∧ (∀ d ∈ tests, PlannedTest n d) ∧
      args ∈ (Algebra.pair (Packing.retraction n tests) (Packing.sec n)).traces := by
  cases args with
  | nil =>
    refine ⟨1, [], Nat.one_pos, by simp, (trace_iff_applyList_ne_bot _ []).mpr ?_⟩
    intro hz
    have ht := Behavior.pair_apply (Packing.retraction 1 []) (Packing.sec 1) (Top.top : Behavior)
    change Algebra.pair _ _ = (⊥ : Behavior) at hz
    rw [hz, bot_apply, top_apply, top_apply] at ht
    exact _root_.bot_ne_top ht
  | cons f args =>
    obtain ⟨t, ht⟩ := exists_term (ofCode f)
    obtain ⟨xs, hxs⟩ := term_arguments args
    obtain ⟨r, s, hadm, hpair⟩ := (Completion.mem_A _).mp h
    have ha := (trace_iff_applyList_ne_bot _ _).mp hpair
    rw [List.map_cons, applyList, Behavior.pair_apply, ← ht, ← hxs] at ha
    obtain ⟨n, tests, hn, hs, hc⟩ :=
      callback_planned_approximation t xs (dominance t xs r s hadm ha)
    refine ⟨n, tests, hn, hs, (trace_iff_applyList_ne_bot _ _).mpr ?_⟩
    simpa only [List.map_cons, applyList, Behavior.pair_apply, ht, hxs] using hc

end Hstar.GenericABind

namespace Hstar.Observation.Completion

open Behavior

open ABindFieldBoxes

/-- The arity and recursive forwarding tests suffice for all observations. -/
theorem A_eq_sSup_plannedPairs [GenericABind.Packing] : A = sSup
    {c | ∃ (n : Nat) (tests : List Behavior), 0 < n ∧ (∀ d ∈ tests, GenericABind.PlannedTest n d) ∧
      c = embed (Algebra.pair (GenericABind.Packing.retraction n tests) (GenericABind.Packing.sec n))} := by
  apply le_antisymm
  · intro args ha
    obtain ⟨n, tests, hn, hs, hr⟩ := GenericABind.planned_pair_covers_trace ha
    have hle : embed (Algebra.pair (GenericABind.Packing.retraction n tests) (GenericABind.Packing.sec n)) ≤ sSup
        {c | ∃ (m : Nat) (ds : List Behavior), 0 < m ∧ (∀ d ∈ ds, GenericABind.PlannedTest m d) ∧
          c = embed (Algebra.pair (GenericABind.Packing.retraction m ds) (GenericABind.Packing.sec m))} :=
      le_sSup ⟨n, tests, hn, hs, rfl⟩
    exact hle hr
  · apply sSup_le
    rintro c ⟨n, tests, _, hs, rfl⟩
    exact le_sSup (show embed (Algebra.pair (GenericABind.Packing.retraction n tests) (GenericABind.Packing.sec n)) ∈
      {c | ∃ r s : Behavior, Algebra.Admissible r s ∧ c = embed (Algebra.pair r s)} from
      ⟨_, _, (GenericABind.Packing.retraction_exact n tests (fun d hd => (hs d hd).safe)).le, rfl⟩)

/-- The specified completed supremum uses only field-storing sections
and exact retractions made from a decoder and finitely many safe tests. -/
theorem A_eq_sSup_safePairs [GenericABind.Packing] : A = sSup
    {c | ∃ (n : Nat) (tests : List Behavior), (∀ d ∈ tests, GenericABind.Packing.SafeTest n d) ∧
      c = embed (Algebra.pair (GenericABind.Packing.retraction n tests) (GenericABind.Packing.sec n))} := by
  apply le_antisymm
  · rw [A_eq_sSup_plannedPairs]
    apply sSup_le
    rintro c ⟨n, tests, _, hs, rfl⟩
    exact le_sSup ⟨n, tests, fun d hd => (hs d hd).safe, rfl⟩
  · apply sSup_le
    rintro c ⟨n, tests, hs, rfl⟩
    exact le_sSup (show embed (Algebra.pair (GenericABind.Packing.retraction n tests) (GenericABind.Packing.sec n)) ∈
      {c | ∃ r s : Behavior, Algebra.Admissible r s ∧ c = embed (Algebra.pair r s)} from
      ⟨_, _, (GenericABind.Packing.retraction_exact n tests hs).le, rfl⟩)

/-- Exact cancellation pairs suffice for the specified completed supremum. -/
theorem A_eq_sSup_exactPairs : A = sSup
    {c | ∃ r s : Behavior, Algebra.comp r s = Algebra.denote .identity ∧
      c = embed (Algebra.pair r s)} := by
  apply le_antisymm
  · rw [A_eq_sSup_safePairs]
    apply sSup_le
    rintro c ⟨n, tests, hs, rfl⟩
    exact le_sSup ⟨_, _, GenericABind.Packing.retraction_exact n tests hs, rfl⟩
  · apply sSup_le
    rintro c ⟨r, s, he, rfl⟩
    exact le_sSup (show embed (Algebra.pair r s) ∈
      {c | ∃ r t : Behavior, Algebra.Admissible r t ∧ c = embed (Algebra.pair r t)} from
      ⟨r, s, he.le, rfl⟩)

end Hstar.Observation.Completion
