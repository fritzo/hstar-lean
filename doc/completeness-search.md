# Bounded completeness evidence

This search tests finite observations, not admissibility by a negative guard.
Stress pairs have separate Lean proofs that their composite is I. Generated
pairs are enumerated by the candidate's own grammar. Each reported success
carries a proof of `Succeeds`, constructed by the executable evaluator.
Lack of a bounded success is never a proof of nonconvergence or incompleteness.

## Reproduction

```sh
lake build pairSearch
lake exe pairSearch 3 3000
lake exe pairSearch 3 3000 scan 118098
```

The arguments are generation depth and head-observation fuel. Depth three
enumerates 6,167 expressions, with duplicates. Tests use four trailing TOP
probes. The search is outside the proof-library entry point.

`Search/HeadEval.lean` contains the certified evaluator.
`Search/StressPairs.lean` proves the stress-pair and diagnostic equations.
`Search/Main.lean` runs the bounded experiments.

The scan grammar is `r (λi. s a (gate i s b) c (i d))`, followed by zero,
one, or two BOT arguments. Its nine constants include K, KI, their join,
self-application, lower, I, push, BOT, and TOP. Six supplied-function forms
include composition and nested section calls. A fixed permutation spreads
short runs across the parameter space. The scan retains a finite set of
cover witnesses and searches the whole generated bank when that set fails.

## Initial observations

The advisor's context is built from

```text
F r s = r (λi. s K lower BOT (i TOP)).
```

It does not distinguish type raising from the whole generated family.
In particular `(I,I)` passes. Adding one BOT argument rejects `(I,I)`;
the exact BOT equation is proved in `stress_identity_bot`. But the
type-raising pair still produces TOP, and `post(W,joinArgs)` also passes.
These positive equations are proved independently of the executable search.
At sufficient fuel, the original `(push,pull)` seed also passes this test.

A stronger gated template is

```text
G r s = r (λi. s K (i ∘ lower) BOT (i TOP)).
```

It keeps the supplied function strict at BOT, avoiding the immediate DIV
shortcut of the previous probe. Nevertheless `compose((W,joinArgs),(lower,K))`
passes G followed by one through four BOT arguments in the bounded search.
Thus these probes still do not refute completeness. The search is evidence
about these observations only, not a general completeness argument.

At depth three and fuel 3,000, every listed gated/BOT probe has a generated
witness, and both stress pairs pass all probes. Fuel 1,000 misses even some
known positive stress observations; the executable warns on such calibration
failures. Counts of bounded successes therefore depend on fuel.

## Full initial grammar scan

At generation depth three and fuel 3,000, all 118,098 templates were tested
against type raising, projection/injection, and `(λx.x x, K)`. All three
pairs have checked exact retraction equations. There were 81,216 positive
observations within the fuel bound. All had generated witnesses; the retained
cover contained just the seven seeds and these three further pairs:

```text
compose((W,joinArgs), (lower,K))
post(push,pull)
compose((push,pull), compose((W,joinArgs), (lower,K))).
```

This is positive evidence for this grammar, not proof of completeness. Other
callbacks, longer observations, streams, and deeper observations of the stress
pairs remain untested. Increasing fuel can reveal additional successes on
either side. The scan found no counterexample warranting a new generator.

The diagonal/K case now has a proof for all observations:
`diagonalK_le_generated` follows from the greatest-partner theorem for
`(lower,K)`. See [adjoint pair notes](adjoint-pairs.md). The continuation and
projection/injection cases remain bounded evidence.

## Stronger continuation targets

The review at `8252292` suggested the exact section
`λx k. semiCandidate k x`. It and the still larger section
`λx k. x ⊔ semiCandidate k x` are now checked in `ContinuationPairs.lean`.
The optional scan mode adds these two admissible pairs while retaining the
original generated bank:

```sh
lake exe pairSearch 3 3000 guarded-scan 1000
```

This tested 1,000 templates, of which 738 had positive bounded observations.
The guarded targets added 43 positive templates beyond the original three
stress pairs. Every positive template had a generated witness, with ten
witnesses retained in the cover and no bounded gap. The calibration
`s BOT K = TOP` passed. An earlier fuel-10,000 attempt was interrupted for
cost without a conclusion. These are restricted observations, not a proof
that either stronger Church pair lies below the generated aggregate.

## Invariants and next experiments

Both components of every current generated pair preserve binary joins, as
proved in `Semi/Join.lean`. A continuation section `λx k. k x` need not preserve
joins in x, since k may duplicate and interact with its argument.
`continuation_not_preservesJoin` and `typeRaising_not_generated` now prove
this obstruction to literal generation. It does **not** by itself prove that its
Church pair is outside the supremum of generated pairs: covering each finite
observation may use different generated pairs. A separating positive context
or a closed invariant on aggregates is still required.
The [counterexample write-up](generator-counterexample.md) gives the complete
calculation and explains the scope of this obstruction.

The implemented template scan maintains a finite collection of generated
witnesses that cover the tested observations. A new
observation not covered by that collection should trigger a search of the
whole bounded generated family, and then higher fuel/depth before any
mathematical conclusion. Deeper generation and streams remain additional
stress tests.

## Paper-proof obligations

The following are proved local moves: identity, weakening through the
BOT/TOP safety pair, strictness through `(DIV,BOT)`, exchange, copy/join,
the lower/raise and push/pull arity moves, composition, and higher-type
pre/postconjugation. Finite arity errors and outward bubbling are proved.
In addition, greatest admissible partners are proved with either component
fixed to any elementary seed. Six seeds use adjunctions; the DIV/BOT case
uses fixed-point context continuity. Composition and pre/post operations
preserve adjunctions, extending the corresponding completeness cases.

What is not yet established is a decomposition theorem taking an arbitrary
admissible finite normal pair to those moves, even observation by observation.
The template experiments above are not such a theorem. The sufficient
statement that a finite normal pair lies below one finite join of generated
pairs is stronger than merely finding a finite generated witness for each
observation; do not infer it from finiteness of the syntax alone.

Finite Böhm approximants are now proved to cover every head observation in
`Bohm/Cover.lean`, and context continuity lifts the cover to arbitrary contexts.
This removes the approximation dependency. Decomposition or observation-wise
coverage of admissible finite normal pairs remains the completeness problem.
