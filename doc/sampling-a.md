# One exact pair for a finite batch

Suppose a program uses A to produce a Boolean, a tuple, or a function
between finite types. How many admissible pairs must we combine to see
the whole result after the cast? **One pair suffices.** We can even use
the same pair across any prescribed finite batch of callbacks and casts.

[FiniteShape.shared_exact](../Hstar/FiniteCastSample.lean) proves this
for arbitrary concrete callbacks in the contextual SKJ quotient.
The result includes partial values and errors. The pair is exact,
meaning its retraction composed with its section equals identity.
There is no typing assumption on the callback.

## A sequence to try

Use the [identity-seeded basis](a-simple.md) at widths 3, 10, 21, 36, ...
For budget b the width is (2b + 3)(b + 1). Write P(b) for the Church
pair at this width. Each P(b) is below A.

For a finite-range closure c and any callback f, there is a threshold
after which **every** budget satisfies

```text
c (P(b) f) = c (A f).
```

Consequently, to check an upper bound after an arbitrary consumer g,
we have the following equivalent conditions.

* g (c (A f)) is below z.
* For every b, g (c (P(b) f)) is below z.
* For every admissible pair (r,s), g (c (f r s)) is below z.

The consumer can duplicate its argument. In particular, a failed
comparison has a single exact witness. Search can enumerate one sequence
of pairs instead of subsets of pairs. A finite run of successful checks
does not certify the universal condition. The proof gives no computable
stopping rule for an arbitrary callback, and evaluation of a trial can
itself diverge. Dovetail the trials when searching for positive traces.

## Why the same pair works

1. A successful trace of A f gives a finite head derivation.
   [callback_eventually_planned](../Hstar/GenericABind/Approximation.lean)
   replays it at every sufficiently large budget. The tests can depend on
   the derivation and budget.
2. [planned_retraction_le](../Hstar/A/SimpleIdentity.lean) puts every
   such plan below the canonical retraction at the designated width.
   All derivations at that budget use the same section for the outer pair.
   Thus the trace succeeds on P(b) f. Taking a maximum of thresholds
   handles finitely many traces, even across callbacks.
3. For every closed candidate y that fails to bound A f, choose a trace
   proving the failure. Eventually P(b) f fails all those comparisons
   simultaneously when there are finitely many candidates. Its cast is
   itself a closed candidate above P(b) f, so it must bound A f. Closure
   and P(b) below A now give equality.

Step 2 gives [samplePair_batch](../Hstar/A/Eventual.lean) directly for
finite batches of raw upper-bound comparisons. Step 3 only needs a finite
cover of the strictly smaller closed candidates by bounds that still
exclude A f. See `IsClosure.eventually_sample_of_bounds`.

## Where the quantifiers matter

* For arbitrary input families the [selection bounds](typed-selections.md)
  still apply. Four alternatives can be necessary for a Boolean pair.
  Such a worst case cannot occur for the full family of A instances.
* No fixed finite pool works for every callback, even for the Boolean
  cast. [no_fixed_pool](../Hstar/FiniteCastSample.lean) uses a
  [width probe](join-degrees.md) that gives BOT on every pair in the
  pool and TOP on A. Every nonconstant observer distinguishes the extremes.
* Finite trace agreement does not imply equality before casting.
  A callback storing its pair in a raw payload can defeat every finite
  selection. The proof also does not replace A inside an arbitrary
  nonlinear context by a single pair.

## Recursive data

For Scott naturals the range is infinite.
[natType_eventually_sample](../Hstar/RecursiveSample.lean) proves eventual
equality whenever the full result differs from the infinite successor
spine. A nonbottom natural test gives a finite prefix that determines
the result among smaller candidates. If the test gives BOT, a finite
partial numeral is determined by its length.

Even at the infinite spine, `natType_eventually_comparison` proves
eventual agreement on each upper-bound comparison after any consumer.
Indeed, any failure appears on a finite unfolding of the spine. Once
the sample reaches that depth it witnesses the failure. The threshold
can depend on the comparison. Whether the samples must ever reach the
infinite spine itself remains open.

For lists with a finite head cast carrying a `CastBound` certificate,
`CastBound.list_eventually_sample` proves equality after any consumer
unchanged by closing the tail to TOP at a fixed depth. This includes
a shared observation of multiple elements.

## Raw polynomial casts

[Polynomial.Sample](../Hstar/Polynomial/Sample.lean) proves the same
boundary for two questions. Does the entire cast result eventually
agree for every callback? Does every failed comparison after an arbitrary
consumer have a single admissible witness? Both hold exactly when
all constructors are nullary, including the empty signature.

For the negative direction, store the pair in one unrestricted payload
and read it back. Consider an upper bound formed by duplicating each
admissible pair *before* taking the join. Every single instance passes.
Duplicating *after* the join lets the consumer choose a retraction from
one instance and a section from another. Applying the first to the
second at BOT can now return TOP. This refutes even the comparison
claim, which would not follow from failure of exact selection alone.

## Review

```sh
lake build Hstar.FiniteCastSample
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.FiniteCastSample
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Polynomial.Sample
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.RecursiveSample
lake test
```
