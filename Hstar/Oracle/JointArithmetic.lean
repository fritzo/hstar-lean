module

public import Hstar.Oracle.Joint
public import Hstar.Oracle.QLessArithmetic

/-! # Numerical observations in the joint oracle model

Each observation has a certificate consisting of a finite comparison
subtable, a finite normalization subtable, and a pure convergence
certificate. Canonical representatives are verified arithmetically.
-/

@[expose] public noncomputable section

namespace Hstar.JointOracle

open Observation Observation.Behavior ClosedLambda QLess
open PartrecCompiler (Found converges_iff_found encodeTerm)
open Quoting (CODE QUOTE denote_quoteTerm quoteTerm representative)
open PlotkinFlat (eqC quote)

/-- The behavior used to compile a row from its input and output codes. -/
def normBuilder : Behavior := lam3 (cst eqC ⋆ v2 ⋆ (cst CODE ⋆ v0) ⋆ v1)

private def normAtomSyntax (t u : Term) : Term :=
  .app (.app (termOf normBuilder) (quoteTerm t)) (quoteTerm u)

private theorem denote_normAtomSyntax (t : Term) :
    (Algebra.denote (normAtomSyntax t (representative (Algebra.denote t))) : Behavior) =
      Norm.normAtom t := by
  apply ext
  intro c
  change app (app (app (Algebra.denote (termOf normBuilder)) (Algebra.denote (quoteTerm t)))
    (Algebra.denote (quoteTerm (representative (Algebra.denote t))))) c = _
  rw [denote_termOf, denote_quoteTerm, denote_quoteTerm, Norm.normAtom_apply, normBuilder]
  simp only [lam3_apply, Algebra.eval, eval_cst, Fin.cases_zero, QUOTE]
  rfl

private def normSyntax : List (Term × Term) → Term
  | [] => .bottom
  | p :: ps => .join (normAtomSyntax p.1 p.2) (normSyntax ps)

private theorem denote_normSyntax (ps : List (Term × Term))
    (h : ∀ p ∈ ps, representative (Algebra.denote p.1) = p.2) :
    (Algebra.denote (normSyntax ps) : Behavior) = Norm.approx (ps.map Prod.fst).toFinset := by
  classical
  induction ps with
  | nil => exact denote_bottom
  | cons p ps ih =>
      have hp := h p List.mem_cons_self
      have ht := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      change app (app (Algebra.denote .j) (Algebra.denote (normAtomSyntax p.1 p.2)))
        (Algebra.denote (normSyntax ps)) = _
      rw [j_apply, ← hp, denote_normAtomSyntax, ht, List.map_cons, List.toFinset_cons]
      exact Finset.sup_insert.symm

private def pairSyntax (a b : Term) : Term := .app (.app .pair a) b

/-- The index of the Church pair of two terms. -/
def pairSyntaxIndex (a b : Nat) : Nat := appIndex (appIndex (encodeTerm .pair) a) b

private theorem primrec_pairSyntaxIndex : Primrec₂ pairSyntaxIndex :=
  (primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const _) Primrec.fst) Primrec.snd).to₂

/-- The program index of one normalization row. -/
def normAtomIndex (p : Nat × Nat) : Nat :=
  appIndex (appIndex (encodeTerm (termOf normBuilder)) (quoteIndex p.1)) (quoteIndex p.2)

private theorem primrec_normAtomIndex : Primrec normAtomIndex :=
  primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const _) (primrec_quoteIndex.comp Primrec.fst))
    (primrec_quoteIndex.comp Primrec.snd)

/-- Compile the rows of a finite normalization table on term indices. -/
def normIndex (ps : List (Nat × Nat)) : Nat := ps.foldr
  (fun p k => appIndex (appIndex (encodeTerm .j) (normAtomIndex p)) k) (encodeTerm .bottom)

theorem primrec_normIndex : Primrec normIndex := by
  have hs : Primrec₂ (fun (_ : List (Nat × Nat)) (x : (Nat × Nat) × Nat) =>
      appIndex (appIndex (encodeTerm .j) (normAtomIndex x.1)) x.2) :=
    (primrec_appIndex.comp (primrec_appIndex.comp (Primrec.const _)
      (primrec_normAtomIndex.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const _) hs

private def encodeRows := List.map (fun p : Term × Term => (encodeTerm p.1, encodeTerm p.2))

private def decodeRows := List.map (fun p : Nat × Nat => (decodeSyntax p.1, decodeSyntax p.2))

private theorem encodeRows_decodeRows (ps : List (Nat × Nat)) : encodeRows (decodeRows ps) = ps := by
  simp [encodeRows, decodeRows, Function.comp_def, encode_decodeSyntax]

private theorem normIndex_encode (ps : List (Term × Term)) :
    normIndex (encodeRows ps) = encodeTerm (normSyntax ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change appIndex (appIndex (encodeTerm .j) (normAtomIndex (encodeTerm p.1, encodeTerm p.2)))
        (normIndex (encodeRows ps)) = _
      rw [ih]
      simp only [normAtomIndex, quoteIndex_encode, normSyntax, normAtomSyntax, Term.join, encodeTerm, appIndex]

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

/-- A certified row maps an input to the least index with the same observations. -/
def representativeIndex (a b : Nat) : Prop :=
  sameObservationsIndex b a ∧ ∀ u < b, ¬ sameObservationsIndex u a

theorem representativeIndex_encode (a b : Term) :
    representativeIndex (encodeTerm a) (encodeTerm b) ↔ representative (Algebra.denote a) = b := by
  rw [representative_eq_iff_sameObservations, representativeIndex, sameObservationsIndex_encode]
  constructor
  · rintro ⟨h, hu⟩
    exact ⟨h, fun t ht he => hu (encodeTerm t) ht ((sameObservationsIndex_encode _ _).mpr he)⟩
  · rintro ⟨h, hu⟩
    refine ⟨h, fun i hi he => hu (decodeSyntax i) (by rwa [encode_decodeSyntax]) ?_⟩
    apply (sameObservationsIndex_encode _ _).mp
    rwa [encode_decodeSyntax]

/-- The index of a program applied to a finite pair of oracle approximants
and then to a finite list of arguments. -/
def observationIndex (m : Nat) (args : List Nat) (ps ns : List (Nat × Nat)) : Nat :=
  applyListIndex (appIndex m (pairSyntaxIndex (oracleIndex ps) (normIndex ns))) args

theorem primrec_observationIndex :
    Primrec fun p : Nat × List Nat × List (Nat × Nat) × List (Nat × Nat) =>
      observationIndex p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  exact primrec_applyListIndex.comp
    (primrec_appIndex.comp Primrec.fst (primrec_pairSyntaxIndex.comp
      (primrec_oracleIndex.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (primrec_normIndex.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (Primrec.fst.comp Primrec.snd)

private theorem observationIndex_encode (m : Term) (args : List Term) (ps ns : List (Term × Term)) :
    observationIndex (encodeTerm m) (args.map encodeTerm) (encodeRows ps) (encodeRows ns) =
      encodeTerm (args.foldl Term.app (.app m (pairSyntax (oracleSyntax ps) (normSyntax ns)))) := by
  rw [observationIndex, show oracleIndex (encodeRows ps) = _ from oracleIndex_encode ps, normIndex_encode]
  exact applyListIndex_encode (.app m (pairSyntax (oracleSyntax ps) (normSyntax ns))) args

/-- The arithmetic matrix for a joint observation relative to a set of
comparison entries. Only the selection of comparison entries uses the set. -/
def observationMatrix (R : Set Nat) (m : Nat) (args : List Nat) : Prop :=
  ∃ ps ns : List (Nat × Nat), (∀ p ∈ ps, Nat.pair p.1 p.2 ∈ R) ∧
    (∀ p ∈ ns, representativeIndex p.1 p.2) ∧
    ∃ e, Found (observationIndex m args ps ns) e

theorem observationMatrix_mono {R S : Set Nat} (h : R ⊆ S) {m : Nat} {args : List Nat}
    (hm : observationMatrix R m args) : observationMatrix S m args := by
  obtain ⟨ps, ns, hp, hn, he⟩ := hm
  exact ⟨ps, ns, fun p hmem => h (hp p hmem), hn, he⟩

private theorem observationMatrix_syntax (R : Set Nat) (m : Term) (args : List Term) :
    observationMatrix R (encodeTerm m) (args.map encodeTerm) ↔
      ∃ ps ns : List (Term × Term), (∀ p ∈ ps, pairIndex p ∈ R) ∧
        (∀ p ∈ ns, representative (Algebra.denote p.1) = p.2) ∧
        ∃ e, Found (encodeTerm (args.foldl Term.app
          (.app m (pairSyntax (oracleSyntax ps) (normSyntax ns))))) e := by
  constructor
  · rintro ⟨ps, ns, hp, hn, he⟩
    refine ⟨decodeRows ps, decodeRows ns, ?_, ?_, ?_⟩
    · intro p hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      simpa only [pairIndex, encode_decodeSyntax] using hp q hq
    · intro p hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      apply (representativeIndex_encode _ _).mp
      simpa only [encode_decodeSyntax] using hn q hq
    · rwa [← observationIndex_encode, encodeRows_decodeRows, encodeRows_decodeRows]
  · rintro ⟨ps, ns, hp, hn, he⟩
    refine ⟨encodeRows ps, encodeRows ns, ?_, ?_, ?_⟩
    · intro p hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      exact hp q hq
    · intro p hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      exact (representativeIndex_encode _ _).mpr (hn q hq)
    · rwa [observationIndex_encode]

private theorem trace_of_tables (m : Term) (args : List Term) (ps ns : List (Term × Term))
    (hn : ∀ p ∈ ns, representative (Algebra.denote p.1) = p.2) :
    (∃ e, Found (encodeTerm (args.foldl Term.app
      (.app m (pairSyntax (oracleSyntax ps) (normSyntax ns))))) e) ↔
      args.map Code.ofTerm ∈ (app (Algebra.denote m)
        (Algebra.pair (oracle ps.toFinset) (Norm.approx (ns.map Prod.fst).toFinset))).traces := by
  rw [← converges_iff_found, ← trace_denote_foldl]
  change _ ∈ (app (Algebra.denote m) (Algebra.pair
    (Algebra.denote (oracleSyntax ps)) (Algebra.denote (normSyntax ns)))).traces ↔ _
  rw [denote_oracleSyntax, denote_normSyntax ns hn]

theorem mem_meaning_iff_observationMatrix (m : Term) (args : List Term) :
    args.map Code.ofTerm ∈ (meaning (prog (Algebra.denote m))).carrier ↔
      observationMatrix Trees.tableIndex (encodeTerm m) (args.map encodeTerm) := by
  classical
  simp only [observationMatrix_syntax, meaning, OTerm.osem, Completion.mem_iSup]
  constructor
  · rintro ⟨⟨⟨ps, hp⟩, ns⟩, ht⟩
    let rows := ns.toList.map fun t => (t, representative (Algebra.denote t))
    have hn : ∀ p ∈ rows, representative (Algebra.denote p.1) = p.2 := by
      intro p h
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
      rfl
    refine ⟨ps.toList, rows, fun p h => (Trees.tableIndex_pair_iff p.1 p.2).mpr
      (hp (Finset.mem_toList.mp h)), hn, (trace_of_tables _ _ _ _ hn).mpr ?_⟩
    have hrows : rows.map Prod.fst = ns.toList := by
      dsimp only [rows]
      rw [List.map_map]
      exact List.map_id _
    simpa only [hrows,
      Finset.toList_toFinset, prog, OTerm.interp, approx, OTerm.pairApprox, QLess.approx]
      using (Completion.mem_embed _ _).mp ht
  · rintro ⟨ps, ns, hp, hn, ht⟩
    refine ⟨⟨⟨ps.toFinset, fun p h => (Trees.tableIndex_pair_iff p.1 p.2).mp
      (hp p (List.mem_toFinset.mp h))⟩, (ns.map Prod.fst).toFinset⟩, ?_⟩
    exact (Completion.mem_embed _ _).mpr ((trace_of_tables _ _ _ _ hn).mp ht)

/-- Joint observations admit the same universal set bound as comparison
alone. The least comparison table is itself closed and is contained in
each closed table, so the certificate remains valid in every such table. -/
theorem mem_meaning_iff_forall_arithmetic_closed (m : Term) (args : List Term) :
    args.map Code.ofTerm ∈ (meaning (prog (Algebra.denote m))).carrier ↔
      ∀ R : Set Nat, (∀ p, arithmeticStep R p → p ∈ R) →
        observationMatrix R (encodeTerm m) (args.map encodeTerm) := by
  rw [mem_meaning_iff_observationMatrix]
  constructor
  · intro h R hR
    exact observationMatrix_mono (fun p hp => (mem_tableIndex_iff_forall_arithmetic_closed p).mp hp R hR) h
  · exact fun h => h Trees.tableIndex fun _ => arithmeticStep_tableIndex

end Hstar.JointOracle
