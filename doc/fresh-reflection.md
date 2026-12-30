# Conditional reflection without fresh names

A single comparison between two ranked programs supports implication,
double negation elimination and both universal binders. Introducing a
fresh variable takes one positive Horn rule. A separate substitution rule
acts on program indices. These are theorems about **any** relation obeying
the specified clauses. The completion supplies a model.

Lean names below are in `Hstar.Observation.Completion.Reflection.Small`.
The earlier [finite calculus](formal-reflection.md) is the reference for
the [reduction to Horn rules](reflection-roadmap.md).

## Reading a comparison

Each side consists of a natural number and a program. A query `p = (n,f)`
holds at environment `e` when the ranked judgment `H(n,f e)` holds. Rank
zero compares the two projections of its input. At rank `n+1` the judgment
excludes every argument satisfying rank `n`. Write `p <= q` for a sequent,
read as entailment in the same environment. It is a new relation on
queries, distinct from observational order. Its intended model, `Implies`,
quantifies over all completed environments.

Write `p[t]` for substitution by a program `t`. This composes the body
of `p` on the right with `t`. Write `p & q` for the existing ranked
conjunction `Query.meet`, `~p` for `Query.neg`, and `fail` for the
impossible equation between the least and greatest behaviors.
`unit` tests the least behavior against itself.

## Ten Horn clauses

[Core](../Hstar/Oracle/FreshReflection.lean) requires a preorder closed
under substitution, binary meets, generic challenge introduction and
elimination, and rank-zero separation. Read the double arrows below
as two rules each. All the letters in a rule are universally quantified.

```
                                    => p <= p
p <= q, q <= u                      => p <= u
p <= q                              => p[t] <= q[t]
                                    => p & q <= p
                                    => p & q <= q
p <= q, p <= u                      => p <= q & u

p <= (n+1,f)                       <=> p[tl] & challenge(n,f) <= fail

                                    => (0,f) <= (1,promote(0,f))
                                    => (1,promote(0,f)) <= (0,f)
```

Here `hd` and `tl` project the first and second fields of a pair.
The challenge has rank `n` and body `w ↦ f (tl w) (hd w)`. It is the
ordinary substitution combinator applied to the composite of `f` with
`tl`, and to `hd`. The generic environment carries the new argument
first. Only its tail occurs in the old hypothesis. Every particular
instance follows by pulling back along a pairing program
(`Core.eliminate`). The body `promote(0,f)` uses a separating observer
to turn equality into absence of a counterexample.
[ReflectionLevels](../Hstar/Oracle/ReflectionLevels.lean) gives the programs
for promotion and meet. Their laws are assumptions of the small calculus,
verified in the model. The clause count excludes equations for program
operations, rank arithmetic and the definitions of the term builders.

## Why classical reasoning works

Every positive rank already presents its own possible refutation.
[Core.negation](../Hstar/Oracle/FreshLogic.lean) first derives
`p <= ~q` exactly when `p & q <= fail` by taking a challenge independent
of its first argument. For a positive-rank query `a`, the generic
challenge therefore entails `~(a[tl])`. It contradicts `(~~a)[tl]`.
One use of introduction gives `~~a <= a`. The separation clauses transfer
this result to rank zero. Explosion and the ordinary implication
adjunction follow with `arrow(p,q) = ~(p & ~q)`. This spelling can be
larger than the old rank-optimized implication.

## A trap in universal introduction

The right adjoint needs a repacked argument. Put
`pack w = pair (hd w) (tl w)`. Then [Core.universal](../Hstar/Oracle/FreshBinder.lean)
derives the following equivalence for the original universal program.

```
p <= all(q)  <=>  p[tl] <= q[pack]
```

The right-hand side checks the body only on pairs. Omitting `pack`
would make the reverse use of the rule unsound. Take `q` to be the
equation between identity and `pack`. It holds on every pair and fails
at the least behavior (`repacking_needed`). The unrestricted introduction
direction still works. A binder restricted to any predicate `g` is the
universal binder applied to `arrow(g[hd],q)`.

## One closed judgment

An environment violating a sequent satisfies `p & ~q`. Let `counter(p,q)`
be this query. [single](../Hstar/Oracle/FreshJudgment.lean) identifies
semantic entailment with the next ranked judgment on its body. Its rank
is one plus the maximum of the left rank and the right rank plus one.
`Core.fold` proves the equivalence inside the calculus given the one
extra clause `p <= unit`. It works in both directions, so the binary
relation can also be read as an abbreviation for a closed assertion.
This gives no guarantee that expanding the abbreviation is cheap.

```sh
lake build Hstar.Oracle.FreshJudgment
lake env leanchecker Hstar.Oracle.FreshLogic
lake test
```

## Equality on a shared parameter

[Logic](../Hstar/Oracle/FreshEquality.lean) adds three clauses.
Every predicate entails `unit`, which entails equality of identity with
itself. The third clause tests equality of two fields and permits a
single replacement in a predicate on a pair. Use a triple whose first
field is itself a pair of alternatives. The second field is the shared
environment. Pulling this rule back along a triple of programs derives
the full substitution rule. In particular `Logic.flatten` folds and
unfolds any sequent as one closed assertion.

## Comprehension as a witness rule

[Coverage](../Hstar/Oracle/FreshWitness.lean) is equivalent in the core
to the assertion that every environment admits a witness. For a test
`a` on the pair of a witness and an environment, the rule is

```
a[pack] <= p[tl]  =>  unit <= p
```

The conclusion can discard the test because `p` depends only on the
environment. The proof of `covers_iff` instantiates `p` with the assertion
that some argument passes. Conversely, negating an independent
conclusion would rule out every witness. `Covers.inContext` retains
arbitrary additional hypotheses in this rule. An explicit section,
a program choosing witnesses, suffices for coverage (`covers_section`).
Coverage does not ask for one.

The [collection scheme](../Hstar/Oracle/FreshLanguage.lean) takes
`a = agreement(d,q)`. Here `d` is a query recognizing the data and
`q` is any ranked query on a datum and the original environment. The
test checks whether the witness has exactly the required zeros at
every datum. The same witness is used throughout. `Logic.collect_iff`
derives the original collection judgment from this scheme and conversely
in the new language. The scheme asserts existence. It is a substantive
additional principle, even though its displayed form is Horn. The
completion validates it for every selectable data domain.
