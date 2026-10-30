# Proof plan for SKJ-definability of A

Current status, 2026-10-29: **A is open; DIV and SEMI are proved.** This plan
supersedes the [archived running log](proof-history.md). The latest advice is
[the review at 3e100c1](advice.md#2026-10-29-commit-3e100c1).

## Exact objective

Find a finite closed SKJ term t with

```text
Completion.embed ⟦t⟧ = Completion.A,
A = ⨆ { ⟨r,s⟩ | r ∘ s ≤ I }.
```

Pairs are retraction first. No equality `r ∘ s = I` or condition on `s ∘ r`
is imposed. The witness has no primitive A, infinitary join, or semantic
oracle. Corrected V and P follow the private Pomagma theory, overriding the
dissertation and Z3 recursion bug. The proof uses the concrete H* observation
quotient; a specified Scott/D∞ comparison is a separate task.

## Completed foundations and milestones

| Milestone | Result | Main entry point |
| --- | --- | --- |
| Finite syntax and compilation | SKJ bracket abstraction, lambda-kappa source compilation, derived combinators | `Abstraction.lean`, `LambdaKappa.lean` |
| Concrete observations | Context lemma, extensionality, ordered algebra, finite SKJ representatives | `Solvability.lean`, `Constants.lean` |
| Fixed points and corrected V | Operational leastness and finite unfolding suprema | `LeastFixedPoint.lean`, `DefinableClosure.lean` |
| Independent DIV | Range and fixed points BOT/TOP | `Div.lean` |
| Böhm density | Context observations have finite normal witnesses, including joins and duplication | `BohmCover.lean` |
| Completed observation order | Order embedding preserves joins and unfolding suprema; candidate below A | `ObservationCompletion.lean` |
| Independent SEMI (`b6733c1`) | Original finite candidate has range and fixed points BOT/I/TOP | `Semi.lean` |

SEMI's missing separation step was resolved by extracting one exact
generated type assignment from every failed finite eta comparison. The
assignment precedes the universal environment, retaining shared variable
identities. Finite Boolean-path types supply enough distinct nodes; a
source-weight bound makes extraction terminate. Error bubbling closes the
argument. See [the proof](semi-separation.md),
[the extraction invariant](semi-extraction.md), and
[review reproduction](review-checkpoint.md).

## Candidate and exact missing argument

`Term.generatedPairs` is a finite recursive aggregate over these seeds:

```text
(I,I), (BOT,TOP), (DIV,BOT), (W,joinArgs), (C,C), (lower,K), (push,pull).
```

The operations are

```text
post(r,s) = (B r, B s)
pre(r,s) = (CB s, CB r)
compose(p,q) = (p.r ∘ q.r, q.s ∘ p.s).
```

Every generated pair is admissible. Their aggregate is exactly their
supremum, including against arbitrary completed upper bounds. To conclude
A definability from this candidate it suffices to prove

```text
∀ r s, Admissible r s → pair r s ≤ generatedPairs.
```

`admissible_pair_bound_iff_bohm` reduces this to finite normal component
pairs. A direct operational form asks: for every successful context of an
admissible finite normal pair, find a generated pair or finite generated
join accepted by the same context. This must retain simultaneous demands
on both components, including duplicated and interleaved uses.

## Solved cases and constraints

- Bottom retraction is covered by `(BOT,TOP)`; bottom section is covered by
  `(DIV,BOT)`. All elementary seed cases have greatest-partner proofs.
- For finite normal retractions, `BohmStrictness.lean` decides the necessary
  head condition exactly: every surviving head is the first input. This
  holds branchwise through joins and binders, without inspecting arguments.
- The first-order single-head case is covered when all arguments are
  variables, BOT, or TOP and every binder is used. Variables can be
  duplicated and permuted arbitrarily. `FirstOrderReconstruction.lean`
  compiles the argument map to a generated adjunction, so every admissible
  partner is covered as a whole Church pair.
- Evaluation at I has greatest section
  `T x f = x ⊔ SEMI f x`, now unconditionally proved. The pair `(E_I,T)` is
  exact and dominates every admissible pair with that retraction.
- Admissible retractions sharing a section can be joined. Covering the
  separate Church pairs does not cover the pair with their joined
  retraction; a checked counterexample rules out this shortcut.
- Self-application has admissible sections with no common admissible upper
  bound. Greatest partners cannot solve arbitrary retractions.
- Generated components preserve binary joins. The continuation section C
  does not, so `(E_I,C)` is not literally generated. This does not refute
  supremum coverage. The larger T preserves joins, according to the new
  review, now checked in `PairReconstruction.lean` together with its full
  adjunction. Coverage by the old aggregate remains the immediate test.
- Shared-section continuation closure and saturation cover tuple arities,
  discard, nesting, and old generated queries. Their coverage is a fragment,
  not a reconstruction theorem. Quoted certificates support sound shared
  joins, but no finite SKJ interpreter or completeness is proved.

The detailed examples and equations are in [pair decomposition](pair-decomposition.md).

## Active research sequence

1. Attempt coverage of `(E_I,T)` by the old aggregate. Join preservation
   and its adjunction are now checked. Seek a generated construction or operational
   separation, rather than equating invariant compatibility with coverage.
2. State observation reconstruction precisely and attempt the evaluation
   case and extend the checked first-order head case. Unused binders expose
   the `(K,push)` case; closed functional arguments expose evaluation at I.
   Arguments depending on the first input require a nonlinear case. Use the failed induction case to
   identify needed simultaneous demands. Reuse finite replay/readback and
   SEMI's shared-assignment technique where applicable.
3. Address joins and nonlinear heads. New sound moves must resolve a
   specific failed reconstruction case; avoid indefinite generator growth.
4. If reconstruction stalls, test an explicit computability obstruction.
   In particular, analyze self-application with constant sections `K P`
   satisfying `P P = BOT`. Undecidability of admissibility alone does not
   imply nondefinability: a successful observation may allow lowering unused
   behavior to BOT. A disproof must concern A itself, not one generator set.

Use short research cycles: after a concrete construction, obstruction, or
failed case, update the active argument and commit. Reassess after roughly
one commit's worth of work without a new mathematical constraint. Do not
interpret bounded search failure as a theorem. Continue until A is proved
or refuted, with periodic checkpoints for review.

`PairReconstruction.lean` now states `PairProbeReconstruction` and proves
its equivalence to the old candidate's exact completeness obligation.
A head probe needs one generated pair retaining both components together.
Arbitrary contexts may duplicate the aggregate and use different witnesses
for different copies, so a single-pair context statement would be stronger
than the required head-probe statement.

Coverage itself is proved closed under pre, post, and composition. These
are semantic coverage results, not just the corresponding literal generation
rules. Consequently, coverage of `(E_I,T)` would cover every admissible
evaluation-at-s pair when s is a generated adjoint section. This includes
an entire linear-head class while leaving the base evaluation case explicit.
No new generator has been added.

The first complete reconstruction class is now checked in
`ConjugationCompleteness.lean`: for every closed F, the supremum of
`r ∘ F ∘ s` over all admissible pairs equals SEMI F. Every head probe is
retained by one old generated pair. The generated conjugation aggregate
`semiStep` is idempotent already, so its outer V adds nothing. The proof
passes finite unfolding suprema through contexts and uses join preservation
of generated retractions to absorb conjugation by composition.

This covers arbitrary nonlinear F but requires the pair components to occur
in the matched conjugation pattern. Separate or interleaved uses of r and s
remain the frontier. In particular, this does not prove `(E_I,T)` coverage
or general A completeness.

`ArityAdjoints.lean` checks the opposite arity adjunction `K ⊣ push`.
Its counit `E = K ∘ push` is a proper nonbottom deflation below I. This is
a precise boundary for the conjugation reduction: every post-lifted
admissible conjugation sends E below E, whereas unrestricted SEMI sends E
to I. A reconstruction proof must retain the required shape of its lifted
witness. Simply using an unrestricted conjugation witness is insufficient.
Coverage of `(K,push)` by the old aggregate remains open; no seed is added.

The permutation and variable-duplication compilers are checked in
`PermutationReconstruction.lean` and `StructuralReconstruction.lean`.
Constants are inserted using the arity seeds. The first-order result is
unconditional and uses the original generator family. It excludes unused
binders, joins between head branches, and functional or input-dependent
arguments, rather than assuming those cases solved.

`NonlinearReconstruction.lean` checks the stress pair `(δ,K δ)`, where
`δ x = x x` and `δ δ = BOT`, and an explicit generated witness for a callback
using both components. More generally, `(δ,K P)` is admissible exactly when
`P P = BOT`; no decision procedure for that condition is assumed. The
matched-conjugation theorem already covers that family's observations in
the stated callback class, but not arbitrary uses of its two components.

## Verification and deferred work

Use `lake build` and independent `leanchecker` runs on changed proof modules.
Inspect exported theorem axioms; placeholders and added calculus axioms do
not count as a solution. Keep abstract conditional results distinct from
unconditional theorems in the concrete model. Commit progress on main.

Application on arbitrary completed elements and identification with a
specified Scott/D∞ model remain deferred. They are not required to state
`Completion.ADefinable`. Removing redundant sound seeds, optimizing bracket
abstraction, and compiling the quoted enumeration are deferred unless a
specific reconstruction case needs them.
