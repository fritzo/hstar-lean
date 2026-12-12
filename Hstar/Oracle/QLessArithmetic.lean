module

public import Hstar.Oracle.QLessTrees
public import Hstar.Oracle.QLessCertificates

/-! # Arithmetical matrix for the comparison table -/

@[expose] public noncomputable section

namespace Hstar.QLess

open Observation ClosedLambda
open Hstar.PartrecCompiler (encodeTerm encodeTerm_injective encodeTerm_surjective Found converges_iff_found)
open Hstar.PlotkinFlat (qS qK qJ qApp)
open Hstar.Quoting (quoteTerm)

/-- Application on term indices. -/
def appIndex (a b : Nat) : Nat := Nat.pair a b + 3

theorem primrec_appIndex : Primrec₂ appIndex :=
  (Primrec.nat_add.comp Primrec₂.natPair (Primrec.const 3)).to₂

def decodeSyntax (n : Nat) : Term := Classical.choose (encodeTerm_surjective n)

theorem encode_decodeSyntax (n : Nat) : encodeTerm (decodeSyntax n) = n :=
  Classical.choose_spec (encodeTerm_surjective n)

theorem decode_encodeSyntax (t : Term) : decodeSyntax (encodeTerm t) = t :=
  encodeTerm_injective (encode_decodeSyntax (encodeTerm t))

/-- The index of the syntactic quote of a term with the given index. -/
def quoteIndex (n : Nat) : Nat := encodeTerm (quoteTerm (decodeSyntax n))

theorem quoteIndex_encode (t : Term) : quoteIndex (encodeTerm t) = encodeTerm (quoteTerm t) := by
  rw [quoteIndex, decode_encodeSyntax]

private def quoteIndexStep (history : List Nat) : Nat :=
  let n := history.length
  if n = 0 then encodeTerm (termOf qS)
  else if n = 1 then encodeTerm (termOf qK)
  else if n = 2 then encodeTerm (termOf qJ)
  else
    let p := (n - 3).unpair
    appIndex (appIndex (encodeTerm (termOf qApp)) (history[p.1]?.getD 0)) (history[p.2]?.getD 0)

private theorem primrec_quoteIndexStep : Primrec quoteIndexStep := by
  have hlen : Primrec (List.length : List Nat → Nat) := Primrec.list_length
  have hp := Primrec.unpair.comp (Primrec.nat_sub.comp hlen (Primrec.const 3))
  have hvalue {f : List Nat → Nat} (hf : Primrec f) : Primrec fun h => h[f h]?.getD 0 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hf) (Primrec.const 0)
  apply (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const _) _)
  apply (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const _) _)
  apply (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 2)) (Primrec.const _) _)
  exact primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const _) (hvalue (Primrec.fst.comp hp)))
    (hvalue (Primrec.snd.comp hp))

private theorem quoteIndexStep_correct (n : Nat) :
    quoteIndexStep ((List.range n).map quoteIndex) = quoteIndex n := by
  obtain ⟨t, rfl⟩ := encodeTerm_surjective n
  cases t with
  | s =>
      rw [quoteIndex_encode]
      rfl
  | k =>
      rw [quoteIndex_encode]
      rfl
  | j =>
      rw [quoteIndex_encode]
      rfl
  | app t u =>
      have ht : encodeTerm t < Nat.pair (encodeTerm t) (encodeTerm u) + 3 := by
        have := Nat.left_le_pair (encodeTerm t) (encodeTerm u)
        omega
      have hu : encodeTerm u < Nat.pair (encodeTerm t) (encodeTerm u) + 3 := by
        have := Nat.right_le_pair (encodeTerm t) (encodeTerm u)
        omega
      have h0 : Nat.pair (encodeTerm t) (encodeTerm u) + 3 ≠ 0 := by omega
      have h1 : Nat.pair (encodeTerm t) (encodeTerm u) + 3 ≠ 1 := by omega
      have h2 : Nat.pair (encodeTerm t) (encodeTerm u) + 3 ≠ 2 := by omega
      rw [quoteIndex_encode]
      simp only [quoteIndexStep, encodeTerm, List.length_map, List.length_range, h0, h1, h2,
        ite_false, Nat.add_sub_cancel, Nat.unpair_pair, List.getElem?_map,
        List.getElem?_range ht, List.getElem?_range hu, Option.map_some, Option.getD_some,
        quoteIndex_encode, quoteTerm, appIndex]

theorem primrec_quoteIndex : Primrec quoteIndex := by
  have hs : Primrec₂ fun (_ : Unit) (h : List Nat) => some (quoteIndexStep h) :=
    (Primrec.option_some.comp (primrec_quoteIndexStep.comp Primrec.snd)).to₂
  exact (Primrec.nat_strong_rec (fun (_ : Unit) => quoteIndex) hs fun _ n => by
    rw [quoteIndexStep_correct]).comp (Primrec.const ()) Primrec.id

def atomIndex (p : Nat × Nat) : Nat :=
  appIndex (appIndex (encodeTerm (termOf atomBuilder)) (quoteIndex p.1)) (quoteIndex p.2)

theorem primrec_atomIndex : Primrec atomIndex :=
  primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const _) (primrec_quoteIndex.comp Primrec.fst))
    (primrec_quoteIndex.comp Primrec.snd)

theorem atomIndex_encode (p : Term × Term) :
    atomIndex (encodeTerm p.1, encodeTerm p.2) = encodeTerm (atomSyntax p) := by
  simp only [atomIndex, quoteIndex_encode, atomSyntax, encodeTerm, appIndex]

def oracleIndex (ps : List (Nat × Nat)) : Nat := ps.foldr
  (fun p k => appIndex (appIndex (encodeTerm .j) (atomIndex p)) k) (encodeTerm .bottom)

theorem primrec_oracleIndex : Primrec oracleIndex := by
  have hs : Primrec₂ (fun (_ : List (Nat × Nat)) (x : (Nat × Nat) × Nat) =>
      appIndex (appIndex (encodeTerm .j) (atomIndex x.1)) x.2) :=
    (primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const _)
      (primrec_atomIndex.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const _) hs

theorem oracleIndex_encode (ps : List (Term × Term)) :
    oracleIndex (ps.map fun p => (encodeTerm p.1, encodeTerm p.2)) = encodeTerm (oracleSyntax ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change appIndex (appIndex (encodeTerm .j) (atomIndex (encodeTerm p.1, encodeTerm p.2)))
        (oracleIndex _) = _
      rw [atomIndex_encode, ih]
      rfl

def applyListIndex (a : Nat) (args : List Nat) : Nat := args.foldl appIndex a

theorem primrec_applyListIndex : Primrec₂ applyListIndex :=
  (Primrec.list_foldl Primrec.snd Primrec.fst
    (primrec_appIndex.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂

theorem applyListIndex_encode (a : Term) (args : List Term) :
    applyListIndex (encodeTerm a) (args.map encodeTerm) = encodeTerm (args.foldl Term.app a) := by
  induction args generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (.app a x)

def pairIndex (p : Term × Term) : Nat := Nat.pair (encodeTerm p.1) (encodeTerm p.2)

theorem pairIndex_surjective : Function.Surjective pairIndex := by
  intro k
  refine ⟨(decodeSyntax k.unpair.1, decodeSyntax k.unpair.2), ?_⟩
  simp only [pairIndex, encode_decodeSyntax, Nat.pair_unpair]

theorem pairIndex_injective : Function.Injective pairIndex := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (encodeTerm_injective h₁) (encodeTerm_injective h₂)

/-- A finite subtable and a convergence certificate witness one observation. -/
def observationMatrix (R : Set Nat) (m : Nat) (args : List Nat) : Prop :=
  ∃ ps : List (Nat × Nat), (∀ p ∈ ps, Nat.pair p.1 p.2 ∈ R) ∧
    ∃ e, Found (applyListIndex (appIndex m (oracleIndex ps)) args) e

/-- First-order arithmetic with the set `R` as a parameter. The codes,
finite lists, and convergence certificates are all numerical. -/
def arithmeticStep (R : Set Nat) (k : Nat) : Prop :=
  let (a, m) := k.unpair
  ∀ args : List Nat, (∃ e, Found (applyListIndex a args) e) →
    observationMatrix R m args

private theorem map_decodeSyntax (xs : List Nat) : (xs.map decodeSyntax).map encodeTerm = xs := by
  simp [Function.comp_def, encode_decodeSyntax]

private theorem map_decodePairs (xs : List (Nat × Nat)) :
    (xs.map fun p => (decodeSyntax p.1, decodeSyntax p.2)).map
      (fun p => (encodeTerm p.1, encodeTerm p.2)) = xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [encode_decodeSyntax, ih]

theorem observationMatrix_iff (R : Set Nat) (m : Term) (args : List Term) :
    observationMatrix R (encodeTerm m) (args.map encodeTerm) ↔
      ∃ ps : List (Term × Term), (∀ p ∈ ps, pairIndex p ∈ R) ∧
        ∃ e, Found (encodeTerm (args.foldl Term.app (.app m (oracleSyntax ps)))) e := by
  constructor
  · rintro ⟨ps, hp, he⟩
    let qs := ps.map fun p => (decodeSyntax p.1, decodeSyntax p.2)
    refine ⟨qs, ?_, ?_⟩
    · intro p hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      simpa only [pairIndex, encode_decodeSyntax] using hp q hq
    · have hps : oracleIndex ps = encodeTerm (oracleSyntax qs) := by
        rw [← oracleIndex_encode, map_decodePairs]
      simpa only [hps, ← show encodeTerm (.app m (oracleSyntax qs)) =
        appIndex (encodeTerm m) (encodeTerm (oracleSyntax qs)) from rfl, applyListIndex_encode] using he
  · rintro ⟨ps, hp, he⟩
    refine ⟨ps.map (fun p => (encodeTerm p.1, encodeTerm p.2)), ?_, ?_⟩
    · intro p hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      exact hp q hq
    · rwa [oracleIndex_encode, ← show encodeTerm (.app m (oracleSyntax ps)) =
        appIndex (encodeTerm m) (encodeTerm (oracleSyntax ps)) from rfl, applyListIndex_encode]

theorem arithmeticStep_iff (R : Set Nat) (a m : Term) :
    arithmeticStep R (pairIndex (a, m)) ↔ Follows {p | pairIndex p ∈ R} (a, m) := by
  rw [follows_iff_found]
  simp only [arithmeticStep, pairIndex, Nat.unpair_pair]
  constructor
  · intro h args ha
    rw [← applyListIndex_encode] at ha
    exact (observationMatrix_iff R m args).mp (h _ ha)
  · intro h args ha
    let xs := args.map decodeSyntax
    have hx : xs.map encodeTerm = args := map_decodeSyntax args
    rw [← hx, applyListIndex_encode] at ha
    obtain ⟨ps, hp, he⟩ := h xs ha
    rw [← hx]
    exact (observationMatrix_iff R m xs).mpr ⟨ps, hp, he⟩

theorem arithmeticStep_tableIndex {k : Nat} (hk : arithmeticStep Trees.tableIndex k) :
    k ∈ Trees.tableIndex := by
  obtain ⟨⟨a, m⟩, rfl⟩ := pairIndex_surjective k
  have he : {p | pairIndex p ∈ Trees.tableIndex} = qlessTable := by
    ext p
    exact Trees.tableIndex_pair_iff p.1 p.2
  have hs := (arithmeticStep_iff Trees.tableIndex a m).mp hk
  rw [he] at hs
  exact (Trees.tableIndex_pair_iff a m).mpr
    ((mem_qlessTable a m).mpr ((mem_step_iff_follows _ _).mpr hs))

/-- A universal set quantifier with an explicit arithmetical matrix gives
the lightface coanalytic upper bound for the numerical comparison table. -/
theorem mem_tableIndex_iff_forall_arithmetic_closed (k : Nat) :
    k ∈ Trees.tableIndex ↔ ∀ R : Set Nat, (∀ p, arithmeticStep R p → p ∈ R) → k ∈ R := by
  obtain ⟨⟨a, m⟩, rfl⟩ := pairIndex_surjective k
  rw [show pairIndex (a, m) ∈ Trees.tableIndex ↔ (a, m) ∈ qlessTable from Trees.tableIndex_pair_iff a m]
  constructor
  · intro h R hr
    refine (mem_qlessTable_iff_forall_follows_closed _).mp h {p | pairIndex p ∈ R} ?_
    rintro ⟨b, t⟩ ht
    exact hr _ ((arithmeticStep_iff R b t).mpr ht)
  · intro h
    exact (Trees.tableIndex_pair_iff a m).mp (h Trees.tableIndex fun _ => arithmeticStep_tableIndex)

/-- Equality of pure terms expressed on numerical syntax. -/
def sameObservationsIndex (a b : Nat) : Prop := ∀ args : List Nat,
  (∃ k, Found (applyListIndex a args) k) ↔ ∃ k, Found (applyListIndex b args) k

theorem sameObservationsIndex_encode (a b : Term) :
    sameObservationsIndex (encodeTerm a) (encodeTerm b) ↔ SameObservations a b := by
  constructor
  · intro h args
    simpa only [applyListIndex_encode] using h (args.map encodeTerm)
  · intro h args
    have he : (args.map decodeSyntax).map encodeTerm = args := by
      simp [List.map_map, Function.comp_def, encode_decodeSyntax]
    rw [← he, applyListIndex_encode, applyListIndex_encode]
    exact h _

open Observation.Behavior in
private theorem trace_of_table (m : Term) (args : List Term) (ps : List (Term × Term)) :
    (∃ e, Found (encodeTerm (args.foldl Term.app (.app m (oracleSyntax ps)))) e) ↔
      args.map Code.ofTerm ∈ (app (Algebra.denote m) (oracle ps.toFinset)).traces := by
  rw [← converges_iff_found, ← trace_denote_foldl]
  change _ ∈ (app (Algebra.denote m) (Algebra.denote (oracleSyntax ps))).traces ↔ _
  rw [denote_oracleSyntax]

theorem mem_meaning_iff_observationMatrix (m : Term) (args : List Term) :
    args.map Code.ofTerm ∈ (sem qlessTable m).carrier ↔
      observationMatrix Trees.tableIndex (encodeTerm m) (args.map encodeTerm) := by
  classical
  simp only [observationMatrix_iff, sem, meaning, OTerm.osem, Completion.mem_iSup]
  constructor
  · rintro ⟨⟨ps, hp⟩, ht⟩
    refine ⟨ps.toList, fun p h => (Trees.tableIndex_pair_iff p.1 p.2).mpr
      (hp (Finset.mem_toList.mp h)), (trace_of_table _ _ _).mpr ?_⟩
    simpa only [Finset.toList_toFinset, OTerm.interp, approx] using (Completion.mem_embed _ _).mp ht
  · rintro ⟨ps, hp, ht⟩
    refine ⟨⟨ps.toFinset, fun p h => (Trees.tableIndex_pair_iff p.1 p.2).mp
      (hp p (List.mem_toFinset.mp h))⟩, ?_⟩
    exact (Completion.mem_embed _ _).mpr ((trace_of_table _ _ _).mp ht)

theorem mem_meaning_iff_forall_arithmetic_closed (m : Term) (args : List Term) :
    args.map Code.ofTerm ∈ (sem qlessTable m).carrier ↔
      ∀ R : Set Nat, (∀ p, arithmeticStep R p → p ∈ R) →
        observationMatrix R (encodeTerm m) (args.map encodeTerm) := by
  rw [mem_meaning_iff_observationMatrix]
  constructor
  · intro h R hR
    obtain ⟨ps, hp, he⟩ := h
    exact ⟨ps, fun p hm => (mem_tableIndex_iff_forall_arithmetic_closed _).mp (hp p hm) R hR, he⟩
  · exact fun h => h Trees.tableIndex fun _ => arithmeticStep_tableIndex

end Hstar.QLess
