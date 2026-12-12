module

public import Hstar.Oracle.Strength

/-! # Implicit observation and the diagonal obstruction -/

@[expose] public noncomputable section

namespace Hstar.EffectiveHierarchy

open Arithmetical (asSet)

/-- Every hyperarithmetical predicate occurs as a row. Partial or
conflicting programs may have arbitrary rows. -/
theorem diagonal_not_hyperarithmetical (U : Nat → Nat → Prop)
    (h : ∀ P, Hyperarithmetical P → ∃ e, ∀ n, U e n ↔ P n) :
    ¬ Hyperarithmetical (fun n => U n n) := by
  rintro ⟨hp, hn⟩
  obtain ⟨e, he⟩ := h (fun n => ¬ U n n) ⟨hn, hp.congr fun _ => not_not.symm⟩
  exact iff_not_self (he e)

/-- The set parameter encodes all auxiliary data. An arithmetical readout
of it must give the same answers in every admissible explanation. -/
def ImplicitlyObservable (P : Nat → Prop) : Prop :=
  ∃ (adm : Set Nat → Prop) (read : Set Nat → Nat → Prop),
    (Arithmetical fun x (_ : Nat) => adm (asSet x)) ∧
    (Arithmetical fun x n => read (asSet x) n) ∧
    (∃ R, adm R) ∧ ∀ R, adm R → ∀ n, read R n ↔ P n

theorem ImplicitlyObservable.hyperarithmetical {P : Nat → Prop} (h : ImplicitlyObservable P) :
    Hyperarithmetical P := by
  obtain ⟨adm, read, ha, hr, ⟨S, hs⟩, agree⟩ := h
  constructor
  · refine (ha.imp hr).allSequences.congr fun n => (forall_asSet_iff (p := fun R => adm R → read R n)).trans ?_
    exact ⟨fun h => (agree S hs n).mp (h S hs), fun h R hR => (agree R hR n).mpr h⟩
  · refine (ha.imp hr.neg).allSequences.congr fun n => (forall_asSet_iff (p := fun R => adm R → ¬ read R n)).trans ?_
    exact ⟨fun h => mt (agree S hs n).mpr (h S hs), fun h R hR => mt (agree R hR n).mp h⟩

end Hstar.EffectiveHierarchy

namespace Hstar.QLess

open EffectiveHierarchy Observation Observation.Behavior ClosedLambda PartrecCompiler
open Arithmetical (asSet)

local notation "TOP" => (Top.top : Behavior)

/-- A positive observation on arbitrary program and input indices. -/
def trueTrace (e n : Nat) : Prop :=
  [termOf TOP, termOf (⊥ : Behavior)].map Code.ofTerm ∈
    (sem qlessTable (.app (decodeSyntax e) (numTerm n))).carrier

theorem trueTrace_diagonal_not_hyperarithmetical :
    ¬ Hyperarithmetical (fun n => trueTrace n n) := by
  apply diagonal_not_hyperarithmetical
  intro P hp
  obtain ⟨t, ht⟩ := (computesPredicate_iff_hyperarithmetical P).mpr hp
  refine ⟨encodeTerm t, fun n => ?_⟩
  classical
  rw [trueTrace, decode_encodeSyntax, ht]
  exact (selector_trace (P n)).1

/-- A positive test in a proposed numerical comparison table. -/
def observes (t : Term) (args : List Term) (R : Set Nat) (n : Nat) : Prop :=
  observationMatrix R (encodeTerm (.app t (numTerm n))) (args.map encodeTerm)

theorem observes_arith (t : Term) (args : List Term) :
    Arithmetical fun x n => observes t args (asSet x) n :=
  observationMatrix_arith.comp ((primrec_appIndex.comp
    (Primrec.const (encodeTerm t)) primrec_encodeNum).pair (Primrec.const _))

/-- Closure and exclusivity alone suffice when the program is total
at the least table. No totality assumption is imposed on larger tables. -/
def Explains (t : Term) (R : Set Nat) : Prop :=
  (∀ k, arithmeticStep R k → k ∈ R) ∧
  ∀ n, observes t [termOf TOP, termOf (⊥ : Behavior)] R n →
    ¬ observes t [termOf (⊥ : Behavior), termOf TOP] R n

theorem explains_arith (t : Term) : Arithmetical fun x (_ : Nat) => Explains t (asSet x) :=
  closedTable_arith.conj (((observes_arith t _).imp (observes_arith t _).neg).comp Primrec.snd).all

variable {t : Term} {P : Nat → Prop}

theorem ComputesPredicate.explains (h : ComputesPredicate t P) : Explains t Trees.tableIndex := by
  classical
  refine ⟨fun _ => arithmeticStep_tableIndex, fun n => ?_⟩
  rw [observes, ← mem_meaning_iff_observationMatrix,
    observes, ← mem_meaning_iff_observationMatrix, h, (selector_trace (P n)).1, (selector_trace (P n)).2]
  exact not_not.mpr

theorem ComputesPredicate.agreement (h : ComputesPredicate t P) {R : Set Nat} (hr : Explains t R)
    (n : Nat) : observes t [termOf TOP, termOf (⊥ : Behavior)] R n ↔ P n := by
  classical
  constructor
  · intro yes
    by_contra hn
    apply hr.2 n yes
    apply (mem_meaning_iff_forall_arithmetic_closed _ _).mp _ R hr.1
    rw [h]
    exact (selector_trace (P n)).2.mpr hn
  · intro hp
    apply (mem_meaning_iff_forall_arithmetic_closed _ _).mp _ R hr.1
    rw [h]
    exact (selector_trace (P n)).1.mpr hp

theorem ComputesPredicate.implicitlyObservable (h : ComputesPredicate t P) :
    ImplicitlyObservable P :=
  ⟨Explains t, observes t [termOf TOP, termOf (⊥ : Behavior)], explains_arith t,
    observes_arith t _, ⟨_, h.explains⟩, fun _ hr => h.agreement hr⟩

theorem implicitlyObservable_iff_hyperarithmetical (P : Nat → Prop) :
    ImplicitlyObservable P ↔ Hyperarithmetical P := by
  refine ⟨ImplicitlyObservable.hyperarithmetical, fun hp => ?_⟩
  obtain ⟨_, ht⟩ := (computesPredicate_iff_hyperarithmetical P).mpr hp
  exact ht.implicitlyObservable

end Hstar.QLess
