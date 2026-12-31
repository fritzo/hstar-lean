# A dependent fragment inside the signed calculus

There are checked derivations for open terms, dependent functions and
pairs, quantification, canonical proofs and equality transport. The
construction uses the [three refinement constructors](refinement-transfer.md).
**Raw equality fails function extensionality even for a one-point type.**
This identifies a specific missing piece of a direct embedding of Lean.

## The judgments

Use `[x,e]` for a Church pair of value `x` and environment `e`. Write
`A(e,x)` for membership of this pair in the refinement `A`. A context
`G` is another refinement. Its extension by `A` contains precisely the
pairs `[x,e]` with `e` in `G` and `A(e,x)`. The test for canonical pairs
excludes raw programs having the right projections but arbitrary other
behavior.

An open term is a finite program `t` on environments. Its graph sends
`e` to `[t e,e]`. A section judgment asks the signed Horn calculus to
prove inclusion of `G` in the inverse image of `A` under this graph.
Inclusion is a compiled first-order assertion, so there is no binary
typing relation in the engine. The basic rules are theorems about
derivations in every bundle containing the core and wiring.

The dependent product and sum have the following readings.

```
(pi A B)(e,f)       iff  for every x satisfying A(e,x), B([x,e], f x)
(sigma A B)(e,[x,y]) iff  A(e,x) and B([x,e], y)
```

Abstraction takes a body `t` to the program sending `e,x` to
`t [x,e]`. The section rule works in both directions. Application
uses substitution `S f x e = f e (x e)`. The body type is reindexed
along the graph of the argument. Substitutions between contexts
compose as programs. Pairing and both projections preserve typing,
and the two projections reconstruct each well-typed pair.

## Propositions and equality

A proposition `P` is a refinement of environments. Its proof family
admits just the identity program `I` when `P` holds and no program
otherwise. All proofs in this family are provably equal in context.
Bounded universal quantification over any available family returns
another proposition with the same convention. It is distinct from
taking the raw function space between proof families.

The equality judgment compares term outputs on admitted environments.
It supports transport into any family and beta conversion, including
at arbitrary arguments of the proof interpretations. It compares
entire functions when those outputs happen to be functions.

Consider the one-point family admitting only `I`. Both `I` and
`K I`, where `K x y = x`, preserve the family and agree on all its
inputs. These are formal deductions. Every sound bundle with the
required background fails to prove their unrestricted equality.
On the least input they give the least program and identity respectively.
The family asking whether its index equals identity distinguishes them.
Thus changing only the equality rule would break transport. Families
must also respect the chosen equality.

## Review

All theorems below are in `Hstar.Observation.Completion.Reflection.FirstOrder.Ty`.
See `section_iff`, `Section.var`, `Section.reindex`, `Section.lam_iff`,
`Section.apply`, `Section.pair_iff`, `Section.projections`, `proof_forall`,
`Section.irrelevant`, `EqIn.subst`, `EqIn.beta` and the four results in
`UnitExample`. These are derived rules. A custom source syntax and
a verified compiler from Lean kernel expressions are separate tasks.

```sh
lake build Hstar.Oracle.DependentFunctionLimit
lake env leanchecker Hstar.Oracle.DependentFields Hstar.Oracle.DependentBinding Hstar.Oracle.DependentTruth Hstar.Oracle.DependentFunctionLimit
```
