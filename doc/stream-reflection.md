# Higher-order properties by program comparison and equation solving

One comparison on total bit streams expresses exactly a countable
intersection of open sets. Adding one existentially quantified behavior
reaches exactly the analytic sets. A unary judgment excluding solutions
therefore reaches the coanalytic sets. A finite example separates these
interfaces even when ordinary comparison may use arbitrary completed
parameters.

These are representation theorems in the completed observation model.
They give a way to study possible reflection rules. They do not establish
a proof translation from third-order arithmetic. Lean names are relative
to `Hstar.Observation.Completion`. The earlier
[generated-data interpretation](generated-data.md) gives the checked
second-order proof translation.

## Why a second power set needs a different approach

The whole power set of the natural numbers already exhausts the available
cardinality. Let `ℕ` denote the natural numbers. Each completed value is a
union of finite behavior profiles, so a subset of `ℕ` suffices to specify
it. Cantor's diagonal argument then rules out a surjection from completed
values to arbitrary families of subsets of `ℕ`, for **any** reading of a
value as a family (`no_second_power`).

There is an earlier obstruction for representation by zero sets. A carrier
supporting all relative zero sets must be countable. For each point, choose
a finite test that is nonzero there and vanishes on every other member.
The chosen test determines the point. Consequently even a carrier giving
multiple names to every subset of `ℕ` cannot itself support all zero sets.
See [PowerLimit](../Hstar/Oracle/PowerLimit.lean),
`HasKernels.countable` and `no_kernels_for_sets`.

The obstruction concerns full external power sets. It leaves open stronger
proof systems with restricted internal families or an external hierarchy
of interpretations.

## What one inequality can say

The choice of set representation controls the expressive power of ordinary
order. Write `x ≤ y` for observational order, `BOT` for divergence, `TOP`
for the greatest behavior, and `f x` for application. A letter test returns
the identity `I` on its own letter and `BOT` on every other letter.

| Representation of a subset | Condition on its name | Exact class of families |
|---|---|---|
| Membership by divergence at each numeral | `f x ≤ g x` | Countable systems of implications between fixed membership requirements |
| Total Boolean answers at each numeral | `p x ≠ BOT` | Open |
| Total Boolean answers at each numeral | `f x ≤ g x` | Countable intersections of open sets |
| Total Boolean answers at each numeral | Some `y` solves `f (pair x y) = g (pair x y)` | Analytic |
| Total Boolean answers at each numeral | No such `y` exists | Coanalytic |

The programs in this table may be arbitrary elements of the completion.
The verdict must agree on **all** names of each input. Open means that
every positive instance has a finite prefix guaranteeing success. Analytic
means empty or a continuous image of Baire space, the space of sequences
of natural numbers with the product topology. Coanalytic means the
complement is analytic. These are the versions with arbitrary parameters.

The common argument is `Kernel.comparison_iff_tests` in
[SetComparison](../Hstar/Oracle/SetComparison.lean). At any representation,
a comparison is equivalent to countably many implications between zero
tests. A violated order has a finite separating observation. Conversely,
pack the tests into two tables, one row per implication. On the premise
side apply `DIV`, which sends every nonzero result to `TOP`. The implication
“if the premise vanishes then the conclusion vanishes” is precisely the
comparison of the conclusion with that normalized premise. Packing keeps
the same input for every row.

**Zero-set names.** Normalize through the [kernel retraction](kernel-order.md).
The [classification of paired tests](zero-cut.md) implies that each row
is false or requires every element of some fixed set to be present.
`Kernel.comparable_iff` and `Kernel.comparable_iff_raw` establish both
directions on canonical and arbitrary representatives. Every resulting
family is closed under nonempty intersections. Even “contains zero or one”
fails this criterion, witnessed by the two disjoint singletons
(`Kernel.no_comparable_or`).

**Total streams.** Use the two Boolean selectors as answers. Now a short
program can choose between the two queries (`StreamOrder.eitherBit_at`).
More generally, take a discrete alphabet with a letter test for each
element. A name returns the encoded letter at each Scott numeral, with no
restriction elsewhere. [StreamNames](../Hstar/Oracle/StreamNames.lean)
builds an open test by joining all qualifying finite prefix tests. In the
other direction, canonical tables are increasing joins of finite prefixes.
Any nonzero observation succeeds at a finite stage.

[StreamComparison](../Hstar/Oracle/StreamComparison.lean) turns this into
`StreamOrder.expresses_iff`. Each implication between zero tests is a
union of an open set and a closed set, hence a countable intersection of
open sets in this metrizable space. Conversely one table of open tests
suffices. Compare its normalized zero set with the name of the empty set.
Even the left side of the comparison is fixed.

## Why one witness makes a difference

The quantified variable can range over the entire completion. A
well-formedness promise on the witness is unnecessary.

For the lower bound, [StreamMaps](../Hstar/Oracle/StreamMaps.lean) realizes
a continuous function one output coordinate at a time. Use the open
preimage of each letter to select that letter. With separated alphabets
this gives exactly the continuous functions (`StreamOrder.lift_iff`).
[StreamWitness](../Hstar/Oracle/StreamWitness.lean) checks a proposed
preimage by one equation. One field compares outputs on numeral inputs.
Two more fields check that every entry of the witness is a numeral by its
cast and totality test. All fields inspect the same witness.

For the upper bound, every completed witness is a join of a sequence of
finite behaviors. Give each input letter an additional natural-number
coordinate specifying the next finite behavior. The first projection is
guarded on numerals so its behavior on other inputs cannot leak the
witness. The second projection is joined by Scott closure. Equality of
the two results is a countable intersection of open conditions on the
joint stream. Projecting away the extra coordinate gives an analytic set.
See [StreamAnalytic](../Hstar/Oracle/StreamAnalytic.lean),
`StreamOrder.solvable_iff` for a discrete Polish alphabet with separated
letters. A Polish space admits a complete metric and a countable dense subset.

**A finite separation.** Write `R` for Scott successor and `V` for universal
closure. Precomposition by `R` takes a test `p` to the test
`n ↦ p (R n)`. For a stream `x`, start with the test that returns `I`
on a true bit and `BOT` on a false bit. Applying `V` to precomposition
and then to this test computes at each numeral the join over its tail.
Every tail is live exactly when infinitely many bits are true.

Failure of this comparison can be witnessed by a single observer, returning
`TOP` on the left result and `BOT` on the right. Thus finitely many true
bits admit an existential equation between two finite programs. Ordinary
comparison cannot express this property. Both eventual falsity and infinitely
many true bits are dense, and two dense countable intersections of open sets
in this space must meet by the Baire category theorem.
See [BitStreams](../Hstar/Oracle/BitStreams.lean) and
[FiniteProjection](../Hstar/Oracle/FiniteProjection.lean),
`StreamOrder.finite_iff`, `StreamOrder.finite_programs` and
`StreamOrder.projection_strict`. Finiteness here applies to the two programs.
The quantified variable still ranges over all completed values.

## A candidate reflection judgment

Use one unary judgment `NoRoot e`. It says that for every completed input,
the two projections of the result of `e` differ. Pairing the results of two
programs therefore expresses absence of a solution of their equation.
`StreamOrder.reflected_iff` gives the coanalytic characterization.
Neither this judgment nor its negation can uniformly be replaced by
ordinary order (`StreamOrder.noRoot_not_order` and
`StreamOrder.hasRoot_not_order` in
[StreamReflection](../Hstar/Oracle/StreamReflection.lean)).

[EquationReflection](../Hstar/Oracle/EquationReflection.lean) gives a
positive use of this judgment. `Reflection.Entails a b f g` means that
for every input `x`, the premise `a x ≤ b x` entails `f x ≤ g x`.
A counterexample pairs the input with a separating observer. Joining the
premise's two sides and equating the result to its right side checks the
premise. Pairing this check with the two observer outputs gives one
equation. `Reflection.entails_iff` identifies the conditional comparison
with a single `NoRoot` judgment. Absence from a finite database supplies
no evidence for this judgment.

## A strict hierarchy from one operation

Iterating exclusion gives exactly the finite universal projective levels
on streams with a discrete Polish alphabet and separated letters. Each
step uses the same rule for interpreting one more input. Write `H(n,e)`
for judgment number `n` on a program `e`, and `hd,tl` for the two projections.

```text
H(0,e)       iff  hd e = tl e
H(n+1,e)     iff  for every completed x, H(n,e x) fails
```

Thus `H(1,e)` is `NoRoot e`. The level is external to the program.
[ReflectionLevels](../Hstar/Oracle/ReflectionLevels.lean) proves that
previous levels embed into later ones. All levels permit conjunction.
Every positive level also permits disjunction. To refute a conjunction at
level one, a witness selects a branch with a validated Scott numeral and
gives a counterexample for it. At higher levels, the two quantifiers for a
disjunction can share one pair containing independent challenges.

[ProjectiveStreams](../Hstar/Oracle/ProjectiveStreams.lean) defines
`Universal 0` as the coanalytic sets. A successor takes the complement of
a projection along Baire space. It pairs the input and the new sequence
coordinate by coordinate. This is the usual recursion for the universal
[projective classes](https://fabienhoareau.pages.math.cnrs.fr/Documents/Notes_on_descriptive_set_theory.pdf#page=7)
with parameters, starting at the first class.

`StreamOrder.atLevel_iff` proves that membership in `Universal n` is exactly
representability by `H(n+1,e x)` for some completed program `e`, uniformly
on every name `x`. One direction validates each sequence witness by
an equation. The other uses a sequence to specify an arbitrary join of
finite behaviors. The decoder in this direction is a completed value.

[ReflectionDiagonal](../Hstar/Oracle/ReflectionDiagonal.lean) proves two
strictness results. On all behaviors, no predicate can be negated by
precomposing it with a program. If `f` did so, set `d x = f (x x)` and
apply the proposed negation at `d d`. Yet constant formation `K` supplies
exactly this negation one level up. On sequences of natural numbers, use
each sequence to specify a program and negate the result of applying it
to a guarded name of that sequence. This gives
`StreamOrder.universal_strict` at every finite level.

Strictness is about expressive power under program substitution. No
increase in consistency strength follows from that assertion alone.

## Full second-order truth with finite programs

Every formula of the repository's second-order arithmetic language can be
compiled to a single finite term and a natural number giving its level.
This works for any finite seed, step and decoder satisfying the
[two case equations](generated-data.md). No part of the judgment reads
a formula code.

[RankedQueries](../Hstar/Oracle/RankedQueries.lean) carries the level alongside
the program. An atomic equation starts at level zero. A conjunction takes
the maximum of the two levels. An implication from level `m` to level `n`
uses the maximum of `m+1` and `n`. Both universal quantifiers add two.
These are bounds from one construction. No optimality claim is intended.

For a number quantifier a proposed counterexample includes a datum and
a selector. Selecting from the enumeration must return exactly the
consumer evaluating callbacks at that datum. This equation enforces
membership without a separate predicate for numbers. For a set quantifier,
every completed value already names a set by its zeros. Membership in a
comprehension substitutes its argument into the body.

[ReflectionArithmetic](../Hstar/Oracle/ReflectionArithmetic.lean) proves
`Reflection.lower_at` for every matching environment. For closed sentences,
`Reflection.lower_iff_valid` agrees with the earlier shallow semantics.
`Reflection.lower_sound` transports the earlier proof interpretation
through this equivalence. [FiniteReflection](../Hstar/Oracle/FiniteReflection.lean)
proves `Reflection.finite_translation`, with one finite term working in all
matching environments. Its existence proof does not supply an optimized
term printer or a decision procedure. The level still quantifies over
completed behaviors.

[A calculus for ranked reflection](ranked-calculus.md) now gives direct
proof translations for both arithmetic and full collection. It separates
the abstract inference rules from their soundness in the completion.

## A second interpretation of the first level

[Induction as a reflection principle](inductive-reflection.md) gives an
equivalent characterization on streams by total induction on countable
graphs. The same equivalence fails on unrestricted program inputs.
The distinction suggests keeping exclusion as a general judgment while
using algebraic induction rules for search.

## Review

The following commands rebuild the hierarchy and the finite translation,
replay their kernel checks and run the repository tests.

```sh
lake build Hstar.Oracle.ReflectionDiagonal Hstar.Oracle.FiniteReflection
lake env leanchecker Hstar.Oracle.ReflectionDiagonal
lake env leanchecker Hstar.Oracle.FiniteReflection
lake test
```
