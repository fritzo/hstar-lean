# Which A generators yield closures

A generator is a behavior `g` of the concrete contextual quotient. The
constructor `A` joins its instances `g r s` over admissible pairs of
retractions `r` and sections `s`. Admissibility means `r ∘ s ≤ I`, where
`∘` is function composition, `≤` is contextual observational order, and
`I` is identity. A closure `c` satisfies `I ≤ c` and `c ∘ c = c`.

## The exact criterion

Let `g_n` be the instance at the exact width-`n` pair and `c_n` the
finite join of the instances with indices less than `n`. The empty join
is the least behavior. A trace is a finite list of arguments on which
a behavior converges. The following two conditions are equivalent to
`A g` being a closure.

1. Every trace of identity occurs in some `g_n`.
2. For every `n`, every trace of `c_n ∘ c_n` occurs in some `g_m`.

`TypeConstruction.isClosure_aBind_iff_width_observations` proves the
criterion. The width basis covers every trace of `A g` with a single
instance. Finite-observation continuity lets a single finite prefix
retain all the observations from both occurrences of `A g` in its
square. The proof uses application only on concrete behaviors.

## Pairwise composition and source rules

If `A g` preserves binary joins, `TypeConstruction.aBind_comp_le_iff`
proves that `(A g) ∘ (A h)` lies below a behavior precisely when every
composite `(g r s) ∘ (h t u)` does. The outer pair `(r,s)` and inner pair
`(t,u)` are chosen independently. Thus extensivity and mixed absorption
are necessary and sufficient for an additive cast. The individual
instances may inspect joins.

The source theory `a.theory` gives the unconditional lower bound from
the two binders to the composite. The prototype `types2.theory` adds the
equality and the closure criterion under `ADDITIVE`, meaning preservation
of binary joins. Its `COV` and `CONTRA` predicates certify covariant and
contravariant pair actions. Either implies extensivity and mixed
absorption, so either certificate plus additivity of the cast implies
closure. The source-facing Lean declarations are in
[`Pomagma/GenericTypes.lean`](../Hstar/Pomagma/GenericTypes.lean).

## An alternative using pointwise attainment

If the canonical samples are closures and their outputs at each fixed
input form a finite set, `Behavior.isClosure_aBind_of_pointwise_finite`
proves that A g is a closure. Even arbitrarily late attainment at each
input suffices by `Behavior.isClosure_aBind_of_frequently`. See the
[closure transfer argument](a-genericity.md#transfer-laws).
The width criterion above also covers cases without attainment.
The [duplicated pair counterexample](a-genericity.md#a-join-of-closures-can-fail-idempotence)
shows that closure of every individual instance alone is insufficient.

## Why finite joins matter

The counterexample starts with the disambiguating product closure
`PROD`. At a pair `(r,s)` the generator casts the input with `PROD`,
postcomposes its first field by `r`, and precomposes its second field by
`s`. It fixes the greatest behavior `TOP` at every instance. The
identity instance is `PROD` itself. Two instances compose exactly at the
composite admissible pair.

On the pair of identities, the first application of the cast returns the
join of the admissible pairs, which is `A` itself. The identity instance
of the second cast disambiguates this value, and the result bounds the
pair `(DIV, TOP)`, where `DIV` is the greatest strict function. Applying
the composition callback and then the least behavior converges on that
pair and diverges on `A`. Hence the raw cast fails idempotence despite
extensivity and exact pairwise composition.

## Complexity of recognition

`PartrecCompiler.totality_manyOne_generatorClosure` and
`PartrecCompiler.generatorClosure_manyOne_totality` prove computable
reductions in both directions between closure of a numbered closed
generator and totality of a partial recursive program. Totality means
halting on every natural-number input. The lower bound already uses
generators whose result is independent of the pair.

Given a source program, the reduction constructs a finite program for a
probe that checks one more input each time it is applied to the least
behavior. It converges on all such stacks exactly when the source program
is total. By monotonicity, this is equivalent to the probe being the
greatest behavior. The generator returns the constant function with that
probe as its value. A constant function is a closure exactly when its
value is the greatest behavior.

The reverse reduction takes a test stack and a fuel bound. When no
source convergence witness is found within the bound, the test returns
immediately. Otherwise it waits for a matching observation of the cast.
The source can be identity or the square of the cast. Totality of these
tests expresses exactly extensivity and absorption of the square.

This gives completeness at the second universal level of the arithmetical
hierarchy, written `Pi^0_2`. A predicate at this level has the form
`for every n there exists m such that R(n,m)` for a decidable relation
`R` on natural numbers. For membership of totality, the existential
witness is the computation bound. For hardness, run unbounded search for
`m` at each input `n` and halt when `R(n,m)` holds.

## Review

```sh
lake build
lake test
lake env leanchecker --fresh Hstar.A.GeneratorCharacterization
lake env leanchecker --fresh Hstar.Counterexamples.AGeneratorComposition
lake env leanchecker --fresh Hstar.Pomagma.GenericTypes
lake env leanchecker --fresh Hstar.A.GeneratorComplexity
```
