# A definability review guide

The main theorem was completed on main at **`f88067c` (2026-10-30)**.
`Hstar/ADefinable.lean` supplies an explicit finite SKJ witness and proves
its equality with the specified completed supremum.

This implementation is one of [three proved characterizations of A](a-characterizations.md):
the completed pair supremum, the unique solution of a finite universal Horn
specification, and the explicit finite term. `Hstar/ALeastness.lean` proves
the algebraic uniqueness result; [its review notes](a-leastness.md) give the
source clauses and checks. The present guide reviews the construction and
exact denotation of the finite term.

## Exact statement and witness

```lean
Hstar.Observation.Completion.aConstructor_eq_A :
  Completion.embed (Algebra.denote Term.aConstructor) = Completion.A

Hstar.Observation.Completion.a_definable : Completion.ADefinable
```

Here

```text
A = ⨆ { ⟨r,s⟩ | r ∘ s ≤ I },
aConstructor = quotedTrees (quotedPairDescriptor ∘ treeProgram checkedDescriptorProgram).
```

`Term` has only S, K, J, and binary application as constructors.
`aConstructor` is an explicit definition, without a semantic choice of a
representative. Every helper expands to finite SKJ syntax. Its admission
program takes finite quoted syntax, checks a normalization certificate,
computes a normal tree, and performs a Boolean test. Rejected and malformed
inputs produce BOT.

The theorem's axiom dependencies are exactly Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`. The witness definition itself depends
only on `propext`. There are no placeholders, added calculus axioms, or
assumed realizers for arbitrary host algorithms.

## Suggested review order

1. Read `ADefinable.lean`, `ObservationCompletion.lean::A`, and the four
   constructors of `Syntax.lean::Term`. The target is exact equality in the
   complete observation order.
2. Read `AdaptiveDensity.lean::A_eq_sSup_adaptivePairs`. Finite normal
   component approximation and sufficiently deep masks retain each whole
   Church-pair observation. A shared mask preserves admissibility and the
   correlation between the two fields.
3. Read `AdaptivePairNormal.lean` and `AdaptiveMasks.lean::adaptiveMaskSolvers`.
   Alternating rank and computation-certificate induction computes normal
   masked composites at arbitrary rank. Shared projection chains retain
   earlier sibling certificates through refinement. This needs no source
   admissibility assumption and no fixed-width termination conjecture.
4. Read `CheckedPair.lean`. The host checker is sound, and adaptive synthesis
   gives accepted finite certificates covering the dense family. The exact
   output-supremum theorem is `A_eq_sSup_checkedTrees`. The input need not
   contain rank evidence; certificate soundness and actual comparison of
   the resulting masked pair suffice.
5. Read `CheckedPairTreeProgram.lean` and `CheckedDescriptorTreeProgram.lean`.
   `checkedDescriptorProgram_executes` establishes a finite execution on
   **every raw input tree**, agreeing exactly with `TreeCode.checkedDescriptor`.
   The implementation dependencies are indexed in [the checker guide](quoted-enumerator.md).
6. Read `TreeProgram.lean::realizes`, `QuotedPairDescriptor.lean`, and
   `QuotedTreeEnumeration.lean::embed_quotedTrees_callback`. The actual
   compiler, direct syntax interpreter, and coherent-quote enumerator turn
   that checked algorithm into the explicit finite witness. Joins lie
   outside quotations, so duplicating one callback argument retains a
   single candidate's identity.

The finite identity comparator is the existing eta/Böhm comparison, now
compiled in `EtaCompareTreeProgram.lean`. Its host soundness and completeness
were proved with the SEMI development. The independent SEMI theorem remains
in `Semi.lean`; see [the earlier review checkpoint](review-checkpoint.md).

## Reproduction

The Lean and Mathlib revisions are pinned. From the repository root:

```sh
lake build
lake env leanchecker Hstar.ADefinable
lake env leanchecker --fresh Hstar.ADefinable
lake env lean --stdin <<'LEAN'
import Hstar
#check Hstar.Term.aConstructor
#check Hstar.Observation.Completion.aConstructor_eq_A
#check Hstar.Observation.Completion.a_definable
#print axioms Hstar.Term.aConstructor
#print axioms Hstar.Observation.Completion.a_definable
LEAN
```

The full build, module replay, and fresh replay checks have passed, with
warnings treated as errors. `leanchecker` replays
declarations through Lean's
kernel; `--fresh` also replays the imported dependencies from an empty
environment. It is a separate checking run using the same Lean kernel,
not an implementation-independent proof verifier.

## Scope and separate open questions

The theorem is in the concrete H* solvability quotient embedded in the
complete lattice of unions of observation profiles. It realizes the full
specified supremum there; it is stronger than a least-upper-bound claim
among definable behaviors alone. No application operation on arbitrary
completed elements is needed.

Identification with a specified Scott/D∞ model, extension of application
to all completed elements, and equality with the dissertation's `Simple`
remain separate questions. Completeness of the original `generatedPairs`
or `extendedPairs` is also open; this theorem uses the checked enumerator.
The fixed-width qₙ normalization conjecture is not assumed.
