# Native interpretation and proof cost

The power needed to **observe every true instance** of a principle
can exceed the power needed to **translate every supplied proof**.
A third question is how soon those proofs become discoverable in a
growing [equivalence graph](extensional-atlas.md). We have a sharp example for
the first question and an open research problem for the third.
The [search boundary](search-boundary.md) treats arbitrary completed
inputs and shows why even a completed comparison oracle has limits.

## Three costs with different answers

Keep the units of a quantitative theorem explicit. Recent examples
give a separation for one proof system and a lower bound independent
of the decoder for a different problem.

* **Describing an operation.** A fixed oracle leaves the worst case
  exponential for [Boolean vector operations](vector-cost.md), counting
  distinct applications. Even elementary functions can be expensive
  under a table translation. [Using programs as states](online-vectors.md)
  lets one finite program work across arbitrarily many lengths.
* **Checking a shared derivation.** For the test reading bit `n` of
  a [binary stream](binary-search.md), numbered from zero, two rules
  give an optimal proof of universal success in `n + 3` deductions,
  given the native premises. Exhaustive prefix enumeration at a common
  depth needs at least `2^(n+1)` cases.
* **Discovering a proof.** Neither count measures the smallest saturated
  carrier that contains all needed intermediate terms. A theorem
  establishing an oracle advantage for this cost remains open.

## When a single observation forces an oracle

Consider the following family from [native validity](native-validity.md).
Write application by juxtaposition, `≤` for information order and
`BOT` for the least behavior. Fix two finite programs `P` and `R`.
For a numeral `n`, ask whether this rule holds at **every completed
program** `x`.

```text
P x ≤ R x
-----------
x n = BOT
```

For suitable fixed programs the question is complete for the coanalytic
predicates, written `Π¹₁`. Such a predicate has one universal set
quantifier followed by arithmetic. Completeness here means it belongs
to that class and every predicate in the class reduces to it by a
primitive recursive change of input. The premise expresses closure
under a fixed graph's induction step. The conclusion asks whether
the root belongs to every closed collection.

The following comparison combines existing checked results.

* [Native.hard](../Hstar/Oracle/WorkRuleHard.lean) supplies this family.
  For two finite terms built from substitution, constants and join
  (SKJ) and produced primitive recursively from
  `n`, their closed order comparison is arithmetical by
  [Native.order_arith](../Hstar/Oracle/WorkCompletionGap.lean).
  Equality and failure of order are arithmetical too. By `Native.misses`,
  **no such single comparison** can express the family's exact validity.
  The same reasoning covers any fixed finite Boolean combination.
* A positive observation suffices with the stratified comparison oracle.
  [QLess.exists_query_of_coanalytic](../Hstar/Oracle/Semi.lean) gives
  a program preparing **one query** on each input. Success returns
  identity, failure gives no positive observation. This is a semantic
  result. The cost of preparing the query and justifying the answer
  remains to be measured. The theorem uses the recursive comparison
  table on syntax. In the [completed wrappers](quoting-oracle.md)
  `OLESS` passes the oracle to the program on the right, while the
  flat `QLESS` compares two ordinary quoted programs.

The crucial change was moving a universal quantifier over completed
arguments inside an observation. The rule itself already uses only
ordinary order and equality. Keeping it as a rule preserves that small
vocabulary. Requiring an exact answer about its validity changes the
task. Even allowing every finite term substitution can miss a failing
completed argument, by `Native.gap`.

There is also a way to force hardness **from local requirements**.
For a monotone operation on tables take its least fixed point. Suppose
each primitive recursive child relation has effectively indexed queries
with two properties. Acceptance of all children suffices for acceptance
of the parent. Removing any one child from the final table prevents
one-step acceptance of the parent. With the precise coding hypotheses
of [TreeLaws.hard](../Hstar/Oracle/TreeLaws.lean), these requirements
force coanalytic hardness. The table operation here need only be
monotone. Its continuity is a separate question from continuity of a
program consulting a fixed table on codes. See
[implicit observability](implicit-observability.md).

## What speedup can and cannot show

Classical speedup theorems depend on the proof systems and the cost
measure. [Buss (1994)](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/godelone/index.html)
proved unbounded speedup between successive orders of arithmetic for
specified calculi counting inference steps. In a different accounting,
[Burel (2011)](https://lmcs.episciences.org/861) gives a linear
translation into first-order deduction modulo a rewrite system with
polynomial-time decidable congruence. Which computations count as one
inference matters.

There is a simple limit on a proposed speedup theorem for translators.
Fix a total computable translation of statements, decidable checking of
finite source proofs, and effectively enumerable target proofs with
recognizable conclusions. Assume every source proof has a proof of
its translated conclusion. Measure proofs by full encoded length over
a finite alphabet. For a given length bound, enumerate all source
proofs up to that bound and search for a target proof of each translated
conclusion. All searches finish. The maximum size found, or zero for
an empty list, is a computable upper bound. It can be enormous.
The same argument bounds discovery budgets if a fixed effective
enumeration and saturation procedure eventually discovers every
translated proof conclusion. It says nothing about the size of the
bound at practical budgets or the cost of finding arbitrary truths.

## An experiment about discovery

Compare two translations of the same inductive laws. Require each
to preserve application and substitution on the chosen fragment and
to export conclusions about the same independently supplied programs.
Try a finite [fold representation](fold-arguments.md) and a version
with an explicitly specified completed observer. Keep the source proof,
the checking rules for each observation and the grammar visible.

Measure the smallest class budget at which saturation discovers the
export, alongside the cost of a supplied replay. Charge for any external
answers. With only effective rules, naming an oracle leaves deductions
enumerable. Complete positive discovery for the hard family above is
then impossible. For a fragment with supplied proofs, the interesting
open problem is a **quantitative separation** under these constraints.
Can a stronger observer systematically reduce the intermediate classes
required, even after allowing finite programs to share subexpressions,
change representations and use derived rules?
