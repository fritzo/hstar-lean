# Comparing callbacks under a shared A binder

Consider simplifying a join inside a callback. Both branches can use
the same retraction r and section s. Can a database of closed comparisons
justify a local deletion, even underneath an arbitrary application?

Yes. Retain the pair alongside the result. This yields one closed comparison
with a useful adjunction and an executable pruning pass.

## A closed representation

Work in the contextual order ≤ of H*, where convergence in all contexts
is preserved. SKJ terms use the substitution combinator S, the constant
combinator K and binary join J with application. Write ⊔ for join, I for
identity and ∘ for composition. The [constructor A](a-characterizations.md)
binds an admissible pair, meaning `r ∘ s ≤ I`. A callback x is a function
taking r and s. Define

```text
(x · y) r s = (x r s) (y r s)
C z r s     = z
R x r s     = r (x r s)
E x r s     = s (x r s)
G x         = A (λr s k. k r s (x r s))
x ≼ y       iff G x ≤ G y
```

Here C lifts a constant, R applies the retraction, E applies the section,
and G is the graph encoded by passing three arguments to a continuation k.
The terms `pointTerm` and `graphTerm` in
[ScopedOrder.lean](../Hstar/A/ScopedOrder.lean) implement pointwise
application and the callback passed to A in G.

`below_iff` identifies the comparison with
`A (k · x) ≤ A (k · y)` for every k. In particular k can retain both
fields, use the result twice or ignore it. The proof of `Below.point_mono`
absorbs an application on either side into k. The theorem `greatest`
shows that every relation preserved by application of an arbitrary
callback on the left and sound after binding is contained in ≼.
This characterization concerns one pair and closed callbacks. It makes
no completeness claim for contextual order with several live names.

## Why comparing A x and A y loses information

Let DIV be the greatest strict function, sending the undefined value BOT
to BOT and every other value to the greatest value TOP. Take
`x = C DIV` and `y = λr s. r`. Then `A x = A y = DIV`. But apply each
callback pointwise to `E (C BOT)` before binding. The first gives TOP
using the admissible pair (BOT, TOP). The second gives BOT by cancellation.
Thus `x ≼ y` fails (`forgetful_counterexample`). Merging these callbacks
based on equality of their independently bound values is unsound.

## Horn rules

A Horn rule infers one conclusion from finitely many premises. These
implications have closed terms as arguments. An equivalence supplies two
directions, and a conjunction in a conclusion can be split.

| Premises | Conclusion |
|---|---|
| x ≤ y | x ≼ y |
| x ≼ y and y ≼ z | x ≼ z |
| f ≼ g and x ≼ y | f · x ≼ g · y |
| x ≼ z and y ≼ z | x ⊔ y ≼ z |
| x ≼ y | A x ≤ A y |
| R x ≼ y | x ≼ E y |
| x ≼ E y | R x ≼ y |
| A x ≤ z | x ≼ C z |
| x ≼ C z | A x ≤ z |

The last two rules follow from `below_const_iff`. The two before them are
`adjunction`. The hard ingredient is the [unit law](../Hstar/A/Unit.lean)
`x ≼ E (R x)`. It can fail at an individual admissible pair, for example
(BOT, BOT). The converse cancellation `G (R (E x)) = G x` uses the
exact width basis of A. The adjunction also implies
`G (R (x ⊔ y)) = G (R x ⊔ R y)` by the least upper bound property of joins.
Arbitrary concrete retractions need not preserve joins.

These rules can use a binary table for ≼ or the existing order on graphs.
Only two callback variables are needed for adjunction. For application
one can fire one side at a time on existing nodes. Restricting the set
of terms limits what can be found. Generating `E (R x)` repeatedly
without a demand for those terms would defeat the finite bound.

For a type query with generator g and program u, both
`member_iff` and `raw_member_iff` reduce membership to

```text
g · C u ≼ C u
```

This is equivalent to fixedness under `V (A g)`, with V the least closure
operator. For raw `A g` it suffices to know `I ≤ A g`. This gives a closed
comparison to defer when [finite proof search](effective-a.md) stops.
Replacing it with an unconditional equality would lose the dependency.

## Reduction

[Prune.lean](../Hstar/A/Prune.lean) works on one callback body before
abstraction. Variables 1 and 0 refer to r and s respectively. The input
may contain arbitrary closed SKJ constants. A successful comparison
contains a proof of ≼. A failed search carries no negative evidence.

For example, the pass can simplify the following body under A, even
when the function H duplicates its argument.

```text
H (x ⊔ s (r x ⊔ y))   →   H (s (r x ⊔ y))
```

The comparison `r x ≼ r x ⊔ y` proves `x ≼ s (r x ⊔ y)` by adjunction.
The second branch can still need the pair. The reduced body keeps that
binder. The pass also handles `r (s x)` when x still mentions either field.
It splits a comparison with a retracted join on the left without expanding
the result term. Search depth bounds each branch. The search can branch repeatedly.
A bottom-up sweep uses a supplied solver and returns a proof of graph
equality. `Prune.lower_correct` proves exact H* denotation after composing
the sweep with [stack elimination](a-lowering.md).

## A finite forward pass

[Saturation.lean](../Hstar/A/Saturation.lean) implements a reference
algorithm over pairs of callback bodies. A ground clause has a finite
set of premise comparisons, one conclusion and a proof of the implication.
The supplied constructors cover reflexivity, transitivity, application,
both inclusions into a join, the least upper bound rule, and both directions
of the adjunction. Other checked clauses can use the same interface.

One round adds every conclusion whose premises are all present at the
start of the round. The pass stops at equality of successive tables or
after as many rounds as there were initially missing distinct conclusions.
Each strict round removes at least one missing conclusion. A fixed
vocabulary of n bodies gives at most n² comparisons. This bounds the
number of strict rounds. The simple implementation scans the list of
clauses each round and makes no claim of efficient matching.

`Saturation.mem_saturate_iff` identifies the result exactly with finite
derivability for the supplied ground clauses and seeds. This completeness
is relative to that list. Which instances to materialize is a search
decision. An empty table entry gives no evidence of semantic failure.

The distinction between two uses of the same algorithm matters.

* For exploration, start from any proposed assumptions. The result is
  conditional on them. `Saturation.discharge` proves that if another run
  includes the clauses and derives the assumptions independently, it also
  derives all the conditional conclusions. A run per assumption set is a
  simple way to keep dependencies separate.
* For rewriting, `Saturation.solver` requires proofs of all seeds.
  `Saturation.solver_iff` connects lookup to finite derivability.
  `Saturation.proved` starts with no assumptions. Either verified solver
  can be used alone or as a source of hints for bounded comparison.

### Three rounds from an empty table

Let x be K and y be S. Write W for the duplicator `W f z = f z z`,
lifted as a constant callback. Put `b = R x ⊔ y` and `u = E b`, lifting
x and y in the same way. The [executable checks](../Test/ALowering.lean)
supply four clauses in an order that starts with the desired conclusion.

| Round | New comparisons | Rule |
|---|---|---|
| 1 | R x ≼ b and W ≼ W | Join inclusion and reflexivity |
| 2 | x ≼ u | Adjunction |
| 3 | W · x ≼ W · u | Application |

A single table lookup now lets the reducer replace
`(W · x) ⊔ (W · u)` by `W · u`. With join inclusion omitted, only
reflexivity fires. Supplying `R x ≼ b` as a pending assumption recovers
the conditional table. Reinstating join inclusion proves that assumption.

A practical comparison of search policies could hold the input bodies
and budget fixed, then vary the set of materialized comparisons. Measure
the number of deleted alternatives, remaining binder occurrences, proof
dependencies and peak table size. Count missed rewrites separately from
incorrect rewrites. The checked results above concern soundness and
finite derivability. They do not predict the frequency of these patterns.

The [rule discovery experiment](rule-discovery.md) measures missed deletions
on generated trees and refutes two proposed generalizations.

## Review

```sh
lake build Hstar.A.Saturation
lake env lean Test/ALowering.lean
lake env leanchecker Hstar.A.ScopedOrder
lake env leanchecker Hstar.A.Prune
lake env leanchecker Hstar.A.Saturation
```
