module

import Hstar.JoinContinuity
import Hstar.GenericABind.Complete
import Hstar.GenericABind.Approximation
import Hstar.Oracle.CompletedConstants
public import Hstar.Hereditary.Codes
import Hstar.Hereditary.CodeClosure

/-!
# Every code cast is a closure that preserves joins

The generic ABIND theorems give a basis for A of exact pairs whose
retraction preserves binary joins: an observation of an admissible
instance is an observation of an instance at `(retraction n tests, sec n)`
(`GenericABind.dominance` and `GenericABind.callback_planned_approximation`).
So upper bounds for A, and for every code cast, need only be checked at
admissible pairs whose retractions preserve joins
(`aConstructor_le_of_joinPairs`, `codeRaw_le_of_joinPairs`).

At such an assignment the instance of a code preserves joins, because the
argument occurs once, under the retraction of the result atom (or under
the identity at `any`). A join-preserving function is bounded on a
behavior when it is bounded on a cover of its traces
(`PreservesJoin.app_le_of_trace_cover`). Every trace of a code cast is a
trace of one admissible instance (`codeRaw_trace`), and instances compose.
Hence the cast is idempotent, and it preserves binary joins. Instances
at admissible assignments are strict, so the cast also preserves the empty
join (`codeRaw_bot`); together, it preserves all finite joins.

This holds for every code: any number of bound atoms, and `any` at either
polarity. No readback is used.
-/

@[expose] public section

namespace Hstar.Hereditary

open Observation (Behavior)
open Observation.Behavior

/-! ## Traces and convergence -/

private theorem nil_mem_traces_iff_ne_bot (b : Behavior) : [] ∈ b.traces ↔ b ≠ ⊥ := by
  constructor
  · intro h hb
    rw [hb, traces_bot] at h
    exact h
  · intro hb
    by_contra hn
    apply hb
    apply le_antisymm ?_ _root_.bot_le
    apply (traces_le_iff _ _).mp
    intro args ha
    exfalso
    apply hn
    induction b using Quotient.inductionOn with | h t
    exact (Observation.probe_nil t).mpr (Observation.Probe.converges ha)

private theorem mem_traces_iff_applyList (y : Behavior) (args : List Observation.Code) :
    args ∈ y.traces ↔ applyList y (args.map ofCode) ≠ ⊥ := by
  rw [← nil_mem_traces_iff_ne_bot]
  induction args generalizing y with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, applyList, ← ih, mem_traces_app]

private theorem exists_terms (xs : List Behavior) :
    ∃ ts : List Term, ts.map Algebra.denote = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨ts, hts⟩ := ih
    obtain ⟨t, ht⟩ := exists_term x
    exact ⟨t :: ts, by rw [List.map_cons, ht, hts]⟩

/-! ## A basis of join-preserving pairs -/

private theorem plannedTest_preservesJoin {n : Nat} {d : Behavior}
    (h : GenericABind.PlannedTest n d) : PreservesJoin d := by
  cases h with
  | reject _ h => exact GenericABind.Packing.rejectTest_preservesJoin h
  | field => exact stackMap_preservesJoin _
  | fieldDecode => exact stackMap_preservesJoin _

/-- Every observation of an admissible A instance is an observation of an
admissible instance whose retraction preserves binary joins. -/
theorem exists_joinPair_of_ne_bot (F : Behavior) (xs : List Behavior) (r s : Behavior)
    (hrs : Algebra.Admissible r s) (h : applyList (app (app F r) s) xs ≠ ⊥) :
    ∃ r' s' : Behavior, Algebra.Admissible r' s' ∧ PreservesJoin r' ∧
      applyList (app (app F r') s') xs ≠ ⊥ := by
  obtain ⟨f, rfl⟩ := exists_term F
  obtain ⟨ts, rfl⟩ := exists_terms xs
  have hc := GenericABind.dominance f ts r s hrs h
  obtain ⟨n, tests, _, hp, hn⟩ := GenericABind.callback_planned_approximation f ts hc
  refine ⟨GenericABind.Packing.retraction n tests, GenericABind.Packing.sec n, ?_, ?_, hn⟩
  · have he := GenericABind.Packing.retraction_exact n tests (fun d hd => (hp d hd).safe)
    exact he.le
  · exact GenericABind.Packing.retraction_preservesJoin n tests
      (fun d hd => plannedTest_preservesJoin (hp d hd))

/-- Every trace of a callback is witnessed by an admissible pair whose
retraction preserves binary joins. -/
theorem exists_joinPair_of_trace (F : Behavior) (xs : List Behavior) {args : List Observation.Code}
    (h : args ∈ (applyList (app aConstructor F) xs).traces) :
    ∃ r s : Behavior, Algebra.Admissible r s ∧ PreservesJoin r ∧
      args ∈ (applyList (app (app F r) s) xs).traces := by
  obtain ⟨r, s, hrs, ha⟩ := (aConstructor_head_trace_iff F xs args).mp h
  rw [mem_traces_iff_applyList, ← applyList_append] at ha
  obtain ⟨r', s', hrs', hj, hn⟩ := exists_joinPair_of_ne_bot F _ r s hrs ha
  rw [applyList_append, ← mem_traces_iff_applyList] at hn
  exact ⟨r', s', hrs', hj, hn⟩

/-- Upper bounds for A need only be checked at admissible pairs whose
retraction preserves binary joins. -/
theorem aConstructor_le_of_joinPairs (F : Behavior) (xs : List Behavior) (z : Behavior)
    (h : ∀ r s, Algebra.Admissible r s → PreservesJoin r → applyList (app (app F r) s) xs ≤ z) :
    applyList (app aConstructor F) xs ≤ z := by
  apply (traces_le_iff _ _).mp
  intro args ha
  obtain ⟨r, s, hrs, hj, hn⟩ := exists_joinPair_of_trace F xs ha
  exact (traces_le_iff _ _).mpr (h r s hrs hj) hn

/-- Upper bounds for a code cast need only be checked at admissible
assignments whose retractions preserve binary joins. -/
theorem codeRaw_le_of_joinPairs {n : Nat} (t : Code n) (f z : Behavior) (xs : List Behavior)
    (h : ∀ ρ : Fin n → PairData, (∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) →
      (∀ i, PreservesJoin (ρ i).1) →
        applyList (app (probePair (extendAssign ρ) t).1 f) xs ≤ z) :
    applyList (app (codeRaw t) f) xs ≤ z :=
  codeRaw_le_of_good (fun p => PreservesJoin p.1)
    (fun F xs z hF => aConstructor_le_of_joinPairs F xs z hF) t f z xs h

/-! ## Instances preserve joins -/

/-- At an assignment whose retractions preserve joins, the retraction of
every code preserves joins. -/
theorem probePair_preservesJoin {n : Nat} {ρ : Fin n → PairData}
    (hρ : ∀ i, PreservesJoin (ρ i).1) (t : Code n) :
    PreservesJoin (probePair (extendAssign ρ) t).1 := by
  induction t with
  | atom o =>
    cases o with
    | none => exact identity_preservesJoin
    | some i => exact hρ i
  | arrow a b _ hb =>
    intro f g
    apply ext
    intro x
    rw [sup_app, probe_retract_at, probe_retract_at, probe_retract_at, sup_app, hb]

/-- At an admissible assignment, the retraction of every code is strict. -/
theorem probePair_retract_bot {n : Nat} {ρ : Fin n → PairData}
    (hρ : ∀ i, Algebra.Admissible (ρ i).1 (ρ i).2) (t : Code n) :
    app (probePair (extendAssign ρ) t).1 ⊥ = ⊥ := by
  induction t with
  | atom o =>
    cases o with
    | none => exact Behavior.identity_apply ⊥
    | some i =>
      exact le_antisymm ((app_mono le_rfl _root_.bot_le).trans
        ((Algebra.admissible_iff _ _).mp (hρ i) ⊥)) _root_.bot_le
  | arrow a b _ hb =>
    apply ext
    intro x
    rw [probe_retract_at, bot_apply, hb, bot_apply]

/-! ## Closure and join preservation -/

/-- Every code cast is idempotent on its outputs. -/
theorem codeRaw_idempotent {n : Nat} (t : Code n) (x : Behavior) :
    app (codeRaw t) (app (codeRaw t) x) ≤ app (codeRaw t) x := by
  apply codeRaw_le_of_joinPairs t _ _ []
  intro ρ hρ hj
  simp only [applyList]
  apply (probePair_preservesJoin hj t).app_le_of_trace_cover
  · exact ⟨x, transport_le_codeRaw t hρ x⟩
  · intro args ha
    obtain ⟨σ, hσ, ha⟩ := codeRaw_trace t x [] args ha
    refine ⟨_, ha, ?_⟩
    simp only [applyList]
    rw [← Behavior.comp_apply]
    have hc := congrArg Prod.fst (probePair_extendAssign_comp t ρ σ)
    change (probePair (extendAssign fun i => composePair (ρ i) (σ i)) t).1 =
      Algebra.comp (probePair (extendAssign ρ) t).1 (probePair (extendAssign σ) t).1 at hc
    rw [← hc]
    exact transport_le_codeRaw t (fun i => Algebra.admissible_comp (hρ i) (hσ i)) _

/-- Every code cast is a closure: for every code, with any number of bound
atoms and `any` at either polarity. -/
theorem codeRaw_isClosure_all {n : Nat} (t : Code n) :
    TypeConstruction.IsClosure (codeRaw t) :=
  TypeConstruction.isClosure_of_extensive_idempotent (codeRaw_extensive t) fun x =>
    le_antisymm (codeRaw_idempotent t x) (codeRaw_extensive t _)

/-- Every code cast is strict: it preserves the empty join. -/
theorem codeRaw_bot {n : Nat} (t : Code n) : app (codeRaw t) ⊥ = ⊥ := by
  apply le_antisymm ?_ _root_.bot_le
  apply codeRaw_le_of_joinPairs t _ _ []
  intro ρ hρ _
  simp only [applyList]
  rw [probePair_retract_bot hρ t]

/-- Every code cast preserves binary joins. -/
theorem codeRaw_preservesJoin_all {n : Nat} (t : Code n) : PreservesJoin (codeRaw t) := by
  intro x y
  apply le_antisymm ?_ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  apply codeRaw_le_of_joinPairs t _ _ []
  intro ρ hρ hj
  simp only [applyList]
  rw [probePair_preservesJoin hj t x y]
  exact sup_le_sup (transport_le_codeRaw t hρ x) (transport_le_codeRaw t hρ y)

end Hstar.Hereditary
