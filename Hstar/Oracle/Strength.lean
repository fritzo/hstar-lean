module

public import Hstar.Oracle.ArithmeticFormula
public import Hstar.Oracle.QLessArithmetic
import Hstar.Oracle.QLessPredicates
import Hstar.Oracle.Transfer

/-! # Logical strength of the comparison oracle

The comparison table is complete for lightface coanalytic predicates.
Both outcomes of a total Boolean program are positive observations,
so the completed comparison model computes exactly
the predicates that are coanalytic in both polarities.
-/

@[expose] public noncomputable section

namespace Hstar.EffectiveHierarchy

theorem Coanalytic.congr {p q : Nat → Prop} (hp : Coanalytic p) (h : ∀ n, p n ↔ q n) :
    Coanalytic q := by
  obtain ⟨f, hf⟩ := hp
  exact ⟨f, fun n => (h n).symm.trans (hf n)⟩

/-- A lightface Delta-1-1 predicate and its complement both admit a
universal sequence quantifier over numerical arithmetic. -/
def Hyperarithmetical (p : Nat → Prop) : Prop :=
  Coanalytic p ∧ Coanalytic (fun n => ¬ p n)

end Hstar.EffectiveHierarchy

namespace Hstar.QLess

open EffectiveHierarchy
open PartrecCompiler (Found encodeTerm primrec_found)
open Arithmetical (asSet)

private abbrev Rows := List (Nat × Nat)

private theorem convergence_arith {α : Type*} [Primcodable α] {f : α → Nat} (hf : Primrec f) :
    Arithmetical fun _ a => ∃ e, Found (f a) e :=
  (Arithmetical.ofPrimrecPred (primrec_found.comp (hf.comp Primrec.fst) Primrec.snd)).ex

private theorem comparisonRows_arith {α : Type*} [Primcodable α]
    {f : α → Rows} (hf : Primrec f) : Arithmetical fun x a => ∀ p ∈ f a, Nat.pair p.1 p.2 ∈ asSet x :=
  (Arithmetical.query (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd))).forallMem hf

private theorem observationMatrix_arith :
    Arithmetical fun x (p : Nat × List Nat) => observationMatrix (asSet x) p.1 p.2 := by
  have hf : Primrec (fun p : (Nat × List Nat) × Rows =>
      applyListIndex (appIndex p.1.1 (oracleIndex p.2)) p.1.2) :=
    primrec_applyListIndex.comp
      (primrec_appIndex.comp (Primrec.fst.comp Primrec.fst)
        (primrec_oracleIndex.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst)
  exact ((comparisonRows_arith Primrec.snd).conj (convergence_arith hf)).ex

private theorem arithmeticStep_arith : Arithmetical fun x k => arithmeticStep (asSet x) k := by
  have ha : Arithmetical fun _ (p : (Nat × Nat) × List Nat) =>
      ∃ e, Found (applyListIndex p.1.1 p.2) e :=
    convergence_arith (primrec_applyListIndex.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact ((ha.imp (observationMatrix_arith.comp
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).all).comp Primrec.unpair

private theorem closedTable_arith {α : Type*} [Primcodable α] [Inhabited α] :
    Arithmetical fun x (_ : α) => ∀ k, arithmeticStep (asSet x) k → k ∈ asSet x :=
  (((arithmeticStep_arith.comp Primrec.snd).imp (Arithmetical.query Primrec.snd)).all)

private theorem coanalytic_of_closedTable {P : Nat → Prop} {q : Set Nat → Nat → Prop}
    (hq : Arithmetical fun x n => q (asSet x) n)
    (h : ∀ n, P n ↔ ∀ R : Set Nat, (∀ k, arithmeticStep R k → k ∈ R) → q R n) :
    Coanalytic P :=
  ((closedTable_arith.imp hq).allSequences).congr fun n => forall_asSet_iff.trans (h n).symm

theorem tableIndex_coanalytic : Coanalytic (fun n => n ∈ Trees.tableIndex) :=
  coanalytic_of_closedTable (Arithmetical.query Primrec.id) mem_tableIndex_iff_forall_arithmetic_closed

/-- Completeness of the comparison table for numerical coanalytic
predicates under primitive recursive many-one reductions. -/
theorem coanalytic_reduces_to_tableIndex {P : Nat → Prop} (h : Coanalytic P) :
    ∃ f : Nat → Nat, Primrec f ∧ ∀ n, f n ∈ Trees.tableIndex ↔ P n := by
  obtain ⟨e, r, he, hr, hAcc⟩ := h.has_computable_accessibility
  obtain ⟨f, hf, hred⟩ := Trees.accessibility_reduces_to_qlessTable he.to_comp
  exact ⟨fun n => f (r n), hf.comp hr, fun n => (hred (r n)).trans (hAcc n).symm⟩

theorem sameObservationsIndex_arith :
    Arithmetical fun _ (p : Nat × Nat) => sameObservationsIndex p.1 p.2 :=
  ((convergence_arith (primrec_applyListIndex.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).iff
    (convergence_arith (primrec_applyListIndex.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).all

open Observation in
/-- A comparison-program observation is coanalytic whenever the test arguments
are fixed and the numerical index of the tested program is primitive recursive. -/
theorem observation_coanalytic {m : Nat → Term} (hm : Primrec fun n => encodeTerm (m n))
    (args : List Term) :
    Coanalytic fun n => args.map Code.ofTerm ∈ (sem qlessTable (m n)).carrier :=
  coanalytic_of_closedTable (observationMatrix_arith.comp (hm.pair (Primrec.const _)))
    fun n => mem_meaning_iff_forall_arithmetic_closed (m n) args

open Observation Observation.Behavior ClosedLambda EffectiveHierarchy
open PartrecCompiler (encodeTerm numTerm primrec_encodeNum)

local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)

open Classical in
/-- A single finite program takes an input numeral and the comparison oracle,
then returns the Boolean selector for the predicate's value. -/
def ComputesPredicate (t : Term) (P : Nat → Prop) : Prop := ∀ n,
  sem qlessTable (.app t (numTerm n)) =
    Completion.embed (if P n then K else falseSelector)

private theorem selector_trace (p : Prop) [Decidable p] :
    ([termOf TOP, termOf (⊥ : Behavior)].map Code.ofTerm ∈
      (Completion.embed (if p then K else falseSelector)).carrier ↔ p) ∧
    ([termOf (⊥ : Behavior), termOf TOP].map Code.ofTerm ∈
      (Completion.embed (if p then K else falseSelector)).carrier ↔ ¬ p) := by
  simp only [Completion.mem_embed, List.map_cons, List.map_nil, ← mem_traces_app, ← denote_eq, denote_termOf]
  by_cases hp : p <;>
    simp [hp, k_apply, falseSelector_apply, traces_bot, nil_mem_traces_top]

theorem ComputesPredicate.hyperarithmetical {t : Term} {P : Nat → Prop} (h : ComputesPredicate t P) :
    Hyperarithmetical P := by
  classical
  have ht : Primrec fun n => encodeTerm (.app t (numTerm n)) :=
    QLess.primrec_appIndex.comp (Primrec.const _) primrec_encodeNum
  refine ⟨(QLess.observation_coanalytic ht [termOf TOP, termOf (⊥ : Behavior)]).congr fun n => ?_,
    (QLess.observation_coanalytic ht [termOf (⊥ : Behavior), termOf TOP]).congr fun n => ?_⟩
  · rw [h n]
    exact (selector_trace (P n)).1
  · rw [h n]
    exact (selector_trace (P n)).2

theorem computesPredicate_iff_hyperarithmetical (P : Nat → Prop) :
    (∃ t : Term, ComputesPredicate t P) ↔ Hyperarithmetical P := by
  constructor
  · rintro ⟨_, h⟩
    exact h.hyperarithmetical
  · rintro ⟨hp, hn⟩
    obtain ⟨e, r, he, hr, hp⟩ := hp.has_computable_accessibility
    obtain ⟨f, s, hf, hs, hn⟩ := hn.has_computable_accessibility
    obtain ⟨t, ht⟩ := QLess.Trees.computesPredicate_of_complementary_accessibility
      he.to_comp hf.to_comp hr.to_comp hs.to_comp hp hn
    exact ⟨t, ht⟩

end Hstar.QLess
