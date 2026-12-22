module

public import Hstar.A.Basis
public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Hstar.GenericABind.Approximation
import Hstar.GenericABind.Basis
import Hstar.GenericABind.Complete

/-!
# Simultaneous finite observations of A

Use one sequence of exact basis pairs for all callbacks. Every successful
head observation eventually succeeds on the whole tail of the sequence.
This assertion concerns individual stacks. Arbitrary consumers of A can
combine different instances in ways no single pair can reproduce.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

open Filter GenericABind
open ASimpleIdentity (retract idSec)

/-- The designated section in a run with budget b has width (2b + 3)(b + 1). -/
def sampleWidth (b : Nat) : Nat := (Label.sec 0).width b

def samplePair (b : Nat) : Behavior := widthPair (sampleWidth b)

theorem samplePair_le (b : Nat) : samplePair b ≤ aConstructor := widthPair_le _

attribute [local instance] ASimpleIdentity.packing in
private theorem replay {f : Term} {xs : List Term} (h : CallbackConverges f xs) :
    ∀ᶠ b in atTop, applyList (app (samplePair b) (Algebra.denote f))
      (xs.map Algebra.denote) ≠ ⊥ := by
  have hp : ∀ m, 0 < m → Algebra.pair (retract aConstructor m) (ASimpleIdentity.pSec m) ≤
      aConstructor := by
    rw [aConstructor_eq_fixed]
    exact ASimpleIdentity.pSec_pair_le_fixed
  obtain ⟨b, hb⟩ := callback_eventually_planned f xs h
  refine eventually_atTop.2 ⟨b, fun n hn => ?_⟩
  obtain ⟨tests, ht, he⟩ := hb n hn
  have hw : 0 < (Label.sec 0).width n := by have := (Label.sec 0).width_gt n; omega
  have hr := ASimpleIdentity.planned_retraction_le hp _ tests hw ht
  have hs : Packing.sec ((Label.sec 0).width n) = idSec ((Label.sec 0).width n) := by
    generalize (Label.sec 0).width n = m at hw ⊢
    cases m with
    | zero => omega
    | succ => rfl
  rw [samplePair, sampleWidth, widthPair, pair_apply]
  rw [hs] at he
  exact fun e => he (le_bot_iff.mp ((applyList_mono
    (app_mono (app_mono le_rfl hr) le_rfl) _).trans_eq e))

theorem samplePair_eventually_trace (f : Behavior) (args : List Code)
    (ha : args ∈ (app aConstructor f).traces) :
    ∀ᶠ b in atTop, args ∈ (app (samplePair b) f).traces := by
  obtain ⟨t, rfl⟩ := exists_term f
  obtain ⟨xs, hxs⟩ := term_arguments args
  obtain ⟨r, s, hadm, h⟩ := (aConstructor_callback_trace_iff _ _).mp ha
  rw [trace_iff_applyList_ne_bot, ← hxs] at h
  exact (replay (dominance t xs r s hadm h)).mono fun _ he =>
    (trace_iff_applyList_ne_bot _ _).mpr (by rwa [← hxs])

theorem samplePair_eventually_comparison (f z : Behavior) :
    ∀ᶠ b in atTop, app (samplePair b) f ≤ z ↔ app aConstructor f ≤ z := by
  by_cases h : app aConstructor f ≤ z
  · exact Eventually.of_forall fun b =>
      ⟨fun _ => h, fun _ => (app_mono (samplePair_le b) le_rfl).trans h⟩
  obtain ⟨args, ha, hz⟩ := Set.not_subset.mp (mt (traces_le_iff _ _).mp h)
  exact (samplePair_eventually_trace f args ha).mono fun _ he =>
    ⟨fun e => (hz ((traces_le_iff _ _).mpr e he)).elim, fun e => (h e).elim⟩

/-- A single exact pair answers a whole finite batch, even with different callbacks. -/
theorem samplePair_batch (queries : Finset (Behavior × Behavior)) :
    ∀ᶠ b in atTop, ∀ q ∈ queries, app (samplePair b) q.1 ≤ q.2 ↔ app aConstructor q.1 ≤ q.2 :=
  (eventually_all_finset queries).mpr fun _ _ => samplePair_eventually_comparison _ _

end Hstar.Observation.Behavior
