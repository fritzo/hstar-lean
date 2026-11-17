module

public import Hstar.ALeastness
public import Hstar.GenericABindProbePlan
import Hstar.GenericABindApproximation
import Mathlib.Tactic.TFAE
public import Hstar.GenericABindAdequacy
import Hstar.GenericABindComplete

/-! The operational and exact-pair characterizations of the finite A constructor. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Code Behavior Completion)
open Observation.Behavior

private theorem observes_a_arguments (xs : List Term) :
    Observes (xs.foldl (fun t x => t.app (.code (Code.ofTerm x))) genericA) ↔
      applyList aConstructor (xs.map Algebra.denote) ≠ ⊥ := by
  let m := xs.foldl (fun t x => SKJA.app t (.code (Code.ofTerm x))) SKJA.a
  have insert_eq (ys : List Term) (t : SKJA) :
      (ys.foldl (fun t x => SKJA.app t (.code (Code.ofTerm x))) t).insert genericA =
        ys.foldl (fun u x => u.app (.code (Code.ofTerm x))) (t.insert genericA) := by
    induction ys generalizing t with
    | nil => rfl
    | cons x ys ih => exact ih _
  have compile_eq (ys : List Term) (t : SKJA) :
      Behavior.ofCode ((ys.foldl (fun t x => SKJA.app t (.code (Code.ofTerm x))) t).compile
        (.ofTerm .aConstructor)) =
        applyList (Behavior.ofCode (t.compile (.ofTerm .aConstructor))) (ys.map Algebra.denote) := by
    induction ys generalizing t with
    | nil => rfl
    | cons x ys ih =>
      rw [List.foldl_cons, List.map_cons, applyList, ih]
      rw [SKJA.compile]
      rw [denote_eq]
      rfl
  have h := (closed_adequacy m).trans (converges_iff_ne_bot _)
  dsimp only [m] at h
  rw [insert_eq, compile_eq, SKJA.insert, SKJA.compile, ← denote_eq] at h
  exact h

private theorem term_arguments (args : List Code) :
    ∃ xs : List Term, xs.map (Algebra.denote : Term → Behavior) = args.map ofCode := by
  induction args with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨t, ht⟩ := exists_term (ofCode x)
    obtain ⟨ts, hts⟩ := ih
    exact ⟨t :: ts, by simp only [List.map_cons, ht, hts]⟩

/-- The generic machine determines the concrete behavior by all finite closed SKJ stacks. -/
theorem eq_aConstructor_iff_generic (a : Behavior) :
    a = aConstructor ↔ ∀ xs : List Term, applyList a (xs.map Algebra.denote) ≠ ⊥ ↔
      Observes (xs.foldl (fun t x => t.app (.code (Code.ofTerm x))) genericA) := by
  constructor
  · rintro rfl xs
    exact (observes_a_arguments xs).symm
  · intro h
    have ht (args : List Code) : args ∈ a.traces ↔ args ∈ aConstructor.traces := by
      obtain ⟨xs, hxs⟩ := term_arguments args
      rw [trace_iff_applyList_ne_bot, trace_iff_applyList_ne_bot, ← hxs]
      exact (h xs).trans (observes_a_arguments xs)
    exact le_antisymm ((traces_le_iff _ _).mp fun _ ha => (ht _).mp ha)
      ((traces_le_iff _ _).mp fun _ ha => (ht _).mpr ha)

theorem a_tfae_operational (a : Behavior) :
    List.TFAE [Completion.embed a = Completion.A, a = aConstructor, ASpec a,
      ∀ xs : List Term, applyList a (xs.map Algebra.denote) ≠ ⊥ ↔
        Observes (xs.foldl (fun t x => t.app (.code (Code.ofTerm x))) genericA)] := by
  tfae_have 1 ↔ 2 := (a_tfae a).out 1 2
  tfae_have 2 ↔ 3 := (a_tfae a).out 2 3
  tfae_have 2 ↔ 4 := eq_aConstructor_iff_generic a
  tfae_finish

private theorem planned_pair_covers_trace {args : List Code} (h : args ∈ aConstructor.traces) :
    ∃ (n : Nat) (tests : List Behavior), (∀ d ∈ tests, PlannedTest n d) ∧
      args ∈ (Algebra.pair (ABindFieldBoxes.retraction n tests) (ABindFieldBoxes.pack n)).traces := by
  cases args with
  | nil =>
    refine ⟨0, [], by simp, (trace_iff_applyList_ne_bot _ []).mpr ?_⟩
    intro hz
    have ht := Behavior.pair_apply (ABindFieldBoxes.retraction 0 []) (ABindFieldBoxes.pack 0) (⊤ : Behavior)
    change Algebra.pair _ _ = (⊥ : Behavior) at hz
    rw [hz, bot_apply, top_apply, top_apply] at ht
    exact _root_.bot_ne_top ht
  | cons f args =>
    obtain ⟨t, ht⟩ := exists_term (ofCode f)
    obtain ⟨xs, hxs⟩ := term_arguments args
    have ha : applyList (app aConstructor (Algebra.denote t)) (xs.map Algebra.denote) ≠ ⊥ := by
      rw [ht, hxs]
      exact (trace_iff_applyList_ne_bot _ (f :: args)).mp h
    obtain ⟨n, tests, hs, hc⟩ :=
      callback_planned_approximation t xs ((callback_adequacy t xs).mpr ha)
    refine ⟨n, tests, hs, (trace_iff_applyList_ne_bot _ _).mpr ?_⟩
    simpa only [List.map_cons, applyList, Behavior.pair_apply, ht, hxs] using hc

end Hstar.GenericABind

namespace Hstar.Observation.Completion

open Behavior

open ABindFieldBoxes

/-- The arity and recursive forwarding tests suffice for all observations. -/
theorem A_eq_sSup_plannedPairs : A = sSup
    {c | ∃ (n : Nat) (tests : List Behavior), (∀ d ∈ tests, GenericABind.PlannedTest n d) ∧
      c = embed (Algebra.pair (retraction n tests) (pack n))} := by
  apply le_antisymm
  · rw [← aConstructor_eq_A]
    intro args ha
    obtain ⟨n, tests, hs, hr⟩ := GenericABind.planned_pair_covers_trace ha
    have hle : embed (Algebra.pair (retraction n tests) (pack n)) ≤ sSup
        {c | ∃ (m : Nat) (ds : List Behavior), (∀ d ∈ ds, GenericABind.PlannedTest m d) ∧
          c = embed (Algebra.pair (retraction m ds) (pack m))} :=
      le_sSup ⟨n, tests, hs, rfl⟩
    exact hle hr
  · apply sSup_le
    rintro c ⟨n, tests, hs, rfl⟩
    exact le_sSup (show embed (Algebra.pair (retraction n tests) (pack n)) ∈
      {c | ∃ r s : Behavior, Algebra.Admissible r s ∧ c = embed (Algebra.pair r s)} from
      ⟨_, _, (retraction_exact n tests (fun d hd => (hs d hd).safe)).le, rfl⟩)

/-- The specified completed supremum uses only field-storing sections
and exact retractions made from a decoder and finitely many safe tests. -/
theorem A_eq_sSup_safePairs : A = sSup
    {c | ∃ (n : Nat) (tests : List Behavior), (∀ d ∈ tests, SafeTest n d) ∧
      c = embed (Algebra.pair (retraction n tests) (pack n))} := by
  apply le_antisymm
  · rw [A_eq_sSup_plannedPairs]
    apply sSup_le
    rintro c ⟨n, tests, hs, rfl⟩
    exact le_sSup ⟨n, tests, fun d hd => (hs d hd).safe, rfl⟩
  · apply sSup_le
    rintro c ⟨n, tests, hs, rfl⟩
    exact le_sSup (show embed (Algebra.pair (retraction n tests) (pack n)) ∈
      {c | ∃ r s : Behavior, Algebra.Admissible r s ∧ c = embed (Algebra.pair r s)} from
      ⟨_, _, (retraction_exact n tests hs).le, rfl⟩)

/-- Exact cancellation pairs suffice for the specified completed supremum. -/
theorem A_eq_sSup_exactPairs : A = sSup
    {c | ∃ r s : Behavior, Algebra.comp r s = Algebra.denote .identity ∧
      c = embed (Algebra.pair r s)} := by
  apply le_antisymm
  · rw [A_eq_sSup_safePairs]
    apply sSup_le
    rintro c ⟨n, tests, hs, rfl⟩
    exact le_sSup ⟨_, _, retraction_exact n tests hs, rfl⟩
  · apply sSup_le
    rintro c ⟨r, s, he, rfl⟩
    exact le_sSup (show embed (Algebra.pair r s) ∈
      {c | ∃ r t : Behavior, Algebra.Admissible r t ∧ c = embed (Algebra.pair r t)} from
      ⟨r, s, he.le, rfl⟩)

end Hstar.Observation.Completion

namespace Hstar.Observation.Behavior

/-- The Horn specification still characterizes A with inclusion restricted to exact pairs. -/
theorem eq_aConstructor_iff_aTheory_exact {a : Behavior} :
    a = aConstructor ↔
      app a (Algebra.denote .b) ≤ Algebra.denote .identity ∧
      (∀ g f, app a (app (app (Algebra.denote .b)
        (app (Algebra.denote .b) g)) f) ≤ app g (app a f)) ∧
      (∀ r s, Algebra.comp r s = Algebra.denote .identity → Algebra.pair r s ≤ a) := by
  constructor
  · rintro rfl
    obtain ⟨hb, hnat, hpair⟩ := aSpec_aConstructor
    exact ⟨hb, hnat, fun r s he => hpair r s he.le⟩
  · rintro ⟨hb, hnat, hpair⟩
    refine le_antisymm (le_aConstructor_of_comp_natural hb hnat) ((Completion.embed_le_iff _ _).mp ?_)
    change Completion.embed (Algebra.denote .aConstructor) ≤ _
    rw [Completion.aConstructor_eq_A, Completion.A_eq_sSup_exactPairs]
    apply sSup_le
    rintro c ⟨r, s, he, rfl⟩
    exact (Completion.embed_le_iff _ _).mpr (hpair r s he)

end Hstar.Observation.Behavior
