# Review checkpoint

Prepared on 2026-10-29 after implementing the advice written at `8027762`.
The current checkpoint includes the continuation counterexample requested by
Fritz and the new observational Böhm approximation theorem.
The mathematical/code review range is `8027762..6873a8e`; the following
checkpoint commit only updates this review document.

**A definability and the complete SEMI theorem remain open.** There are no
placeholder proofs or added calculus axioms. Work is paused for review after
this checkpoint.

## Main changes since the advisor review

| Topic | Current result | Entry point |
| --- | --- | --- |
| SEMI repair | Every nonbottom input is sent above I; a nonbottom input below I is sent exactly to I. | `Hstar/SemiRepair.lean::semiCandidate_repair` |
| Completed observation order | An order-reflecting embedding into a complete lattice preserves joins and fixed-point unfolding suprema. The generated candidate lies below A there. | `Hstar/ObservationCompletion.lean` |
| Context continuity | A successful context observation of a directed profile cover already succeeds on a family member, including duplicated occurrences. | `Hstar/ObservationContinuity.lean::context_profile_cover` |
| Böhm approximation | Every successful context observation has a finite normal approximant below the source retaining that observation. | `Hstar/BohmCover.lean::context_bohm_approx` |
| Local A completeness | Every seed has the greatest admissible partner when either component is fixed. Six use adjunctions; DIV/BOT uses continuity. | `Hstar/AdjointPairs.lean`, `Hstar/StrictPairCompleteness.lean` |
| Continuation counterexample | An exact admissible pair is outside literal generation, because its section violates the generators' join invariant. | `Search/StressPairs.lean::typeRaising_not_generated` |
| Certified bounded search | All 81,216 positive bounded observations among 118,098 callback templates had generated witnesses at depth three and fuel 3,000. | `Search/Main.lean`, `doc/completeness-search.md` |

The independent DIV theorem and the concrete observational SKJ algebra from
before the review remain the foundation. Corrected V is
`V a x = μy. x ⊔ a y`; corrected copy/join orientation is `(W,joinArgs)`.

## Suggested review order

1. Read [the generator counterexample](generator-counterexample.md). It is a
   counterexample to literal generation, **not** to coverage by the generated
   supremum. The latter is still an open conjecture. Adding the continuation
   pair is sound, but no theorem yet establishes that this addition is needed
   or sufficient for A.
2. Read [the Böhm approximation argument](bohm-approximation.md), then
   `FiniteDemand.lean`, `BoundedHead.lean`, `NormalReadback.lean`, and the short
   exported theorem in `BohmCover.lean`. The key induction measures only the
   source computation and allows related replacements of all arguments. It
   does not assume the newly compiled approximant takes fewer steps.
3. Read [the local completeness cases](adjoint-pairs.md). These cover whole
   Church pairs, not just sampled observations. The diagonal/K search pair
   is now fully covered by `(lower,K)`. Arbitrary continuation and
   projection/injection coverage remains unproved.
4. Read [the completion scope](completed-observations.md). The constructed
   completion is a completion of the observation **order**. Application has
   not yet been extended to all completed elements, nor has the result been
   identified with a specified Scott/D∞ model. A plain ideal completion
   cannot simply be assumed to preserve existing infinite suprema.

## Exact remaining A obligation

Pairs are retraction first. The current seeds are

```text
(I,I), (BOT,TOP), (DIV,BOT), (W,joinArgs), (C,C),
(lower,K), (push,pull).
```

The operations are

```text
post(r,s)       = (B r, B s)
pre(r,s)        = (CB s, CB r)
compose(p,q)    = (p.r ∘ q.r, q.s ∘ p.s).
```

The finite recursive term `generatedPairs` is proved to be the supremum of
its generated Church pairs, both in the quotient and after the specified
completion embedding. Every generated pair is admissible, hence its
interpretation lies below A in the completion.

The unresolved converse is

```text
∀ r s, r ∘ s ≤ I → ⟨r,s⟩ ≤ generatedPairs.
```

`Completion.ADefinable` states the target in the completed observation order;
`ADefinable_of_generated_complete` is conditional on this converse. There is
no proof, axiom, or placeholder asserting the missing hypothesis.

Böhm approximation now supplies the proposed reduction of individual
observations to admissible finite normal pairs. The open research problem
is their observation-wise coverage by elementary repair moves. One finite
normal pair need not be compact, so finiteness alone does not justify its
being below a single finite generated join. A revised generator set or a
different finite definition strategy is within scope.

## Exact remaining SEMI obligation

The finite SEMI candidate is an extensive idempotent fixing BOT, I, and TOP.
Repair is now proved. A sufficient remaining statement is

```text
x ≰ I → semiCandidate x = TOP.
```

This needs a canonical separation argument, and is not a consequence of
Böhm approximation alone. It is a test of the generators' richness, not a
solved shortcut around A completeness.

## Questions for mathematical review

- Does the concrete solvability/contextual preorder capture the intended H*
  theory, and what completed calculus/Scott model should finish the semantic
  comparison? No identification with the whole D∞ model is claimed.
- Does the finite-demand proof give the desired approximation theorem for
  nondeterministic Böhm trees? In particular, check the argument-stack
  relation, S duplication, J branch exploration, and short-stack extensionality.
- Which local move should handle continuation injection, and is there a
  separating observation that refutes the current supremum conjecture?
- Can an admissible finite normal interaction be decomposed into sound
  generators without using admissibility as an executable negative guard?

## Verification and reproduction

```sh
lake build
lake build pairSearch
lake exe pairSearch 3 3000 scan 118098
```

The first two commands pass. The full scan above was run before this
checkpoint; only proofs and documentation changed afterward. Search failure
within a bound is never treated as mathematical nonconvergence.

`lake env leanchecker Hstar.BohmCover`,
`lake env leanchecker Hstar.StrictPairCompleteness`, and
`lake env leanchecker Search.StressPairs` pass. Exported theorem dependencies
were inspected with `#print axioms`: only `propext`, `Quot.sound`, and where
needed `Classical.choice` occur. No `sorryAx` or additional mathematical axioms
occur. The normal-readback construction produces finite syntax, but no
performance or small-term-size claim is made.
