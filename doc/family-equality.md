# Equality relative to a type

The [one-point counterexample](dependent-binding.md) has a checked
resolution. Identity and constant identity are provably equal as maps
out of the one-point type, yet globally distinct. A predicate separating
them is provably inadmissible as a proposition on this function space.
Transport along typed equality preserves the program verbatim.

## What a type observes

A partial equivalence relation is symmetric and transitive. A value
belongs to the represented type precisely when related to itself.
There is no reflexivity requirement on other values.

Use `[x,y]` for a Church pair, `G(e,f)` for equality of environments,
and `A(e,x,y)` for equality of values in the fiber at `e`. These tests
are [refinements](refinement-transfer.md) of the single arguments
`[e,f]` and `[[x,y],e]`, respectively. A valid family requires

* a partial equivalence on environments,
* partial equivalences on fibers at admitted environments, and
* the same fiber relation at related environments.

`Family.well_iff` reduces all five conditions (two symmetries, two
transitivities and invariance) to a closed proof obligation.
`Family.stable_iff` does the same for a proposition's invariance.
The relations live in the mathematical interpretation. The proof
calculus still uses the existing unary predicate.

## Which rules survive

Related terms `t,u` satisfy `A(e,t e,u f)` whenever `G(e,f)`.
A typed term is related to itself. A context extension reads the
value and environment projections of its argument. Equality ignores
any other behavior. This removes the requirement of a canonical
pair representative.

For functions `h,k`, the dependent function relation at `e` asks for

```
for every x,y with A(e,x,y), require B([x,e], h x, k y).
```

The family `B` lives over the extended context. Invariance transports
the output relation from one representative to the other when proving
symmetry. Only well-typed bodies allow recovering an equality of bodies
from an equality of abstractions on arbitrary environment representations.
The forward abstraction rule needs no such extra premise.

The derived rules include reindexing, dependent application, beta and
eta, function extensionality, pairing and projections, and transport.
Propositions are stable refinements of environments. Their proof
relation relates **all** programs at true indices and none at false
indices. Thus any two terms work equally as erased proofs. Identity is
a stable proposition on typed endpoints. Bounded quantification over
any well-formed family gives another stable proposition.

This is a fragment of dependent type theory. It does not internalize a
universe of all refinements, give a uniform procedure for picking
representatives, or interpret Lean's full kernel.

## Background and review

The approach draws on [Hyland, Robinson and Rosolini's algebraic types](https://www.dpmms.cam.ac.uk/~jmeh1/Research/Pub81-90/hrr90.pdf)
and [dependent functionals in equilogical spaces](https://www.scs.cmu.edu/afs/cs.cmu.edu/user/andrej/www/papers/dependent_functionals.pdf).
Here the specific question is which rules survive compilation into
signed deductions on a single program algebra. A different approach
uses [Coquand and Huber's finitary projections](https://link.springer.com/article/10.1007/s00224-018-9879-9).
Their projections lie below the identity. The extensive closures used
in this repository lie above it.

All theorem names are relative to
`Hstar.Observation.Completion.Reflection.FirstOrder.Family`.
Start at `related_iff`, `well_iff`, `Related.funext_iff`,
`Typed.abstract_iff`, `Typed.eta_pair`, `Related.transport`, `same_functions`,
`any_proof` and `unstable`.

```sh
lake build Hstar.Oracle.FamilyUnit Hstar.Oracle.FamilyFormation Hstar.Oracle.FamilySum
lake env leanchecker Hstar.Oracle.FamilyRelation Hstar.Oracle.FamilyContext Hstar.Oracle.FamilyProduct Hstar.Oracle.FamilySum Hstar.Oracle.FamilyProof Hstar.Oracle.FamilyUnit Hstar.Oracle.FamilyFormation
```
