# Two rules for tests on binary streams

A test succeeds on every canonical binary stream exactly when two
positive Horn rules can prove it, given the necessary native facts.
The opposite sign has **no** such search by countably many finite
Boolean combinations of program comparisons, even with arbitrary
completed constants. For reading bit `n`, sharing equal subproblems
reduces an exhaustive prefix check to exactly `n + 3` deductions.

This is a case for allowing an inductively generated unary judgment.
It also helps distinguish the cost of a proof from the computability
of a proposed oracle.

## The experiment

A binary stream is an infinite sequence of Boolean choices. Its canonical
program is the supremum of its finite prefixes, with unknown tail
`BOT`, the least program. Write `P a b k = k a b` for pairing,
`K x y = x` and `R x y = y` for the selectors, `I` for identity,
`R = K I` and `∘` for composition. Prepending true or false is
application of `P K` or `P R`, respectively. Let `Live f` mean that
`f` returns something other than `BOT` on every canonical stream.
Write `NLESS x y` for failure of the information order `x ≤ y`.

```text
NLESS (f BOT) BOT                         implies Live f
Live (f ∘ (P K)) and Live (f ∘ (P R))     imply Live f
```

Take the least predicate closed under these rules. The first uses
monotonicity. The second splits by first bit. For completeness, every
successful run on a stream already succeeds on some finite prefix by
continuity. The open sets of streams passing at depth `n` increase with
`n`. Compactness of binary streams gives one depth covering every stream.
Induction on that depth gives the derivation. A cycle of splits alone
gives no proof.

[Cantor.exact](../Hstar/Oracle/CantorHorn.lean) formalizes the equivalence.
[Cantor.certificate](../Hstar/Oracle/CantorCode.lean) gives explicit finite
programs for the prefixes. [Cantor.halves](../Hstar/Oracle/CantorStep.lean)
justifies adding both converse split rules for forward inference.
This analysis uses the actual [canonical streams](../Hstar/Oracle/Streams.lean).
It does not identify every program giving the right answers at numeral
inputs with its canonical representative.

## A replay with an exact cost

Number positions from zero. Let `f n` evaluate its argument at the
Scott index of position `n`. The first split of `f (n+1)` yields
the same function `f n` twice, even at malformed tails. Splitting
`f 0` yields the two constant selector functions. The optimal proof
list starts with these two constants, then records `f 0` through
`f n`. Every entry refers only to earlier ones.

An exhaustive check at one fixed depth needs at least depth `n+1`,
giving at least `2^(n+1)` prefixes. For the shared proof, each index
requires a split since evaluation at `BOT` fails. Following the chain
requires all the indices and both distinct leaves. Lean checks the
[residual equalities](../Hstar/Oracle/CantorIndex.lean), the
[upper bound and minimum depth](../Hstar/Oracle/CantorSharing.lean) and
[optimality](../Hstar/Oracle/CantorOptimal.lean). The count is for the
two displayed rules. It excludes proving the equalities, deriving
native premises, finding the terms and saturating the graph. The
example tests the value of sharing and says nothing about the best
possible calculus for reading bits.

## Why no single comparison can replace the rules

The obstruction uses a special property of this program algebra.
A [binary program](../Hstar/Oracle/ChoicesCorners.lean) returning
`BOT` at both mixed corners of `BOT` and `TOP` must return `BOT`
also at two copies of `TOP`, the greatest program.

First consider a single [observer](observation-cover.md). If every
pair of distinct points in a domain can be distinguished by a total
binary selector, each region of the countable cover has at most one
point. Otherwise, compose its probe with the selector and feed in the
two parameters. Each mixed corner vanishes at one of the two points,
so the probe vanishes there. The double greatest corner is live, a
contradiction. Conversely every countable domain admits an observer
by enumerating its elements into a completed table. Thus for these
domains countability is exact. This direction permits a noncomputable
enumeration. See [Cover.countable_iff](../Hstar/Oracle/ObservationCardinality.lean).

There is a stronger obstruction. Suppose programs can read bits on
a domain `X`. For each point `x`, build a program `e x` as follows.
Maximize a two-argument test `d` subject to two requirements.

* Switching its parameter off at `BOT` silences it everywhere on `X`.
* Switching it on at `TOP` still silences it at `x`.

Take `e x = d TOP`. It fails at `x` and returns `TOP` wherever a
readable bit differs from that of `x`. Join two such exceptions with
different bit patterns and the result succeeds everywhere on `X`.
The key detail is that each switched-off version is below every
switched-on version **globally**, even at malformed inputs. This follows
by using the switched-off version as a constant candidate in the
maximization. Hence any probe vanishing on both exceptions vanishes
on their join by the binary corner law.
See [ConditionalMaximum](../Hstar/Oracle/ConditionalMaximum.lean) and
[ConditionalCorner](../Hstar/Oracle/ConditionalCorner.lean).

A positive comparison on the input is a countable conjunction of
implications between zero tests. It is preserved by joining two
exceptions satisfying it. A failed comparison has a countable choice
of a violated implication. Fixing that choice again gives a condition
preserved by this join. Every [finite Boolean query](../Hstar/Oracle/SignedSearch.lean)
therefore splits into countably many such conditions. A sound search
for failure can cover only one bit pattern per condition. There are
uncountably many patterns. This proves
[Cantor.asymmetry](../Hstar/Oracle/CantorFailure.lean).
[Cover.count_reject](../Hstar/Oracle/ComparisonCardinality.lean) also
applies to other representations with readable bits.

## Scope for inference

A finite deduction using only fixed completed parameters, signed
comparisons and programs built uniformly from the input gives a
finite query once its shape is fixed. This includes equality as two
orders. The obstruction quantifies over **all completed test inputs**.
It allows countably many shapes and arbitrary completed constants in
them. It leaves open search on a countable fragment and does not
restrict a witness that itself ranges over all completions. For
example a single failing stream witnesses failure. The proof makes
no claim about the cost of finding it.

For saturation, keep the positive rules separate from any automatic
plans for the negative judgment. The latter can propagate a known
failure without providing a complete source of failures.
