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

## Review

```sh
lake build
lake test
lake env leanchecker --fresh Hstar.A.GeneratorCharacterization
lake env leanchecker --fresh Hstar.Counterexamples.AGeneratorComposition
lake env leanchecker --fresh Hstar.Pomagma.GenericTypes
```
