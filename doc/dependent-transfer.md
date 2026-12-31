# Transferring a dependent proof to a program theorem

Every derivation in [DependentSyntax](../Hstar/Oracle/DependentSyntax.lean)
translates to a proof of a finite program judgment in the
[restriction theory](restriction-principle.md). As a first application,
every closed term of type `(r : Codes) → El r → El r` yields an ordinary
program order fact. Here `Codes` is the universe of observer domains
and `El` reads a domain.

## What the source rules say

The small source calculus has no imports from the program model.
Contexts list the most recent variable first. Terms explicitly carry
substitutions, including the maps dropping a variable and extending
an environment by a term. Terms admit dependent functions, dependent
pairs, a unit value, and a code for the observable universe itself.
The rules include application, abstraction, computation, extensionality,
projections, substitution under both binders and transport.
A judgment of term equality includes typing of both sides.

Propositions include typed equality and universal quantification.
They give proof types, and proofs can be erased. The calculus allows
reflection from a proved equality to term equality. Conversion has
specific rules, including decoding equal codes and pulling a dependent
product or sum through a substitution. It is a deliberately limited
calculus. There is no claim of a complete conversion algorithm, general
inductives, or a hierarchy of universes. There is no code former naming
arbitrary products inside `Codes`. In particular the self code does
not give unrestricted type-in-type with dependent products.

## How the translation works

The target of each judgment is a finite assertion. The function
`Translation.term` compiles nameless syntax to combinators. Substitution
becomes composition, the newest variable becomes the first projection,
and application becomes pointwise application. Types and contexts use
[partial equivalence relations](family-equality.md). Conversion means
the two relations agree on each valid environment. A map of contexts
must carry related environments to related environments. The lift of
a substitution under a binder retains the first projection and acts
on the second.

`Translation.read` is an induction on source derivations.
`Translation.translates` identifies its intermediate judgments with
derivability of `Translation.target`. The final theorem
`Translation.theorem_of_derivation` proves `Work.Proves` directly for
either choice of the base theory. This is proof existence. Some steps
use first-order completeness and give no efficient proof trace.

## Tests

The independent source examples include the polymorphic identity,
a dependent pair packaging the universe at its own code, projection
and pair expansion, and reflexivity under a universal quantifier.
`Translation.nontrivial` rules out a closed choice of an element of
every observable type. `Translation.upper` exports the
[polymorphic bound](polymorphic-order.md) to ordinary program order
for every closed source endomorphism, including the identity. The
closed translation supplies identity as the unused environment.

Use namespaces `Hstar.DependentSyntax` and
`Hstar.Observation.Completion.Reflection.FirstOrder.Translation`.

```sh
lake build Hstar.Oracle.DependentExport
lake env leanchecker Hstar.Oracle.DependentTransfer Hstar.Oracle.DependentExport
```
