# A unique dependent product constructor per domain

The Horn theory proves that each domain has a unique program computing
**all** its canonical dependent products. It also proves that no single
program chooses these constructors on all domains. Along a family
indexed by arbitrary programs, a uniform choice exists **if and only
if the failure detector is constant**.

These are `Work.Proves` results in the
[restriction theory](restriction-principle.md), with no new postulates
for product formation. The underlying existence principle is still the
annihilator request. This improves the [completed-model
construction](observer-products.md) in two ways. One builder suffices
for every result family, and the exact obstruction is now internal.

## What the constructor computes

Write `U` for the observer classifier, `I` for identity, `BOT` for
bottom and `K a` for the constant function at `a`. For an arbitrary
input `r` use the canonical code `R = U r`. Say `x` belongs to `r`
if `r g x ≤ g x` for every program `g`. This depends only on `R`.
Define the binary relation `Builds r w` by two requirements for every
family program `t`.

1. `U (w t) = w t`.
2. A program `f` belongs to `w t` precisely when `R f = f` and
   `f x` belongs to `t x` for all `x` belonging to `r`.

Membership of `R f` tests the section condition alone. Evaluation of
`R f` at members gives the original answers. Ordinary equality of the
canonical forms is typed function equality on that domain.

For construction use the principal order test `p` returning `BOT`
exactly below `R BOT` and the greatest program `TOP` otherwise. Put
`column t k f x = U (t x) k (f x)`. With `⊔` for join the program is

```
w t = U (fun g f => p (column t BOT f) ⊔ g (R (column t I f)))
```

The first term checks all failures at once. The second forces the
canonical form and the remaining closure conditions on results. The
finite term `assembleKey r p` is checked for any terms naming the
inputs. A finite name for every such `p` is not assumed.

## Two observations recover the parameters

Two constant families recover all parameters of the constructor.
`BOT` admits every value. The family `K (K I)` admits only `BOT`
as a result. For `Builds r w` one obtains

```
w BOT I = R
w (K (K I)) BOT = p
```

In particular this is a partial matching if the first column is
restricted to canonical codes. Even without that restriction the
second entry is determined by the first. On a carrier of size `n > 50`
the positive relation occupies less than two percent of the square
after enforcing uniqueness by merging. This bounds stored entries.
We have no measurements of lookup cost or how frequently both terms
will be present. Keep the graph as a first-order formula. The explicit
builder takes the domain and a principal test as arguments, so no
binary table is needed.

## Why variation matters

For `Builds r w` and `Builds s v`, write `T = U s`. Then

```
w ≤ v    iff    R ≤ T  and  R BOT = T BOT.
```

The two observations above give both directions of comparison of the
detectors, since taking a principal test reverses order. For the
converse, let `x` be a member of `R`. Equal detectors ensure that
`y = T I x` belongs to `T`, with `x ≤ y`. A canonical section on
`T` has the same value at `x` and `y`. Membership in the result
type at `y` implies membership at `x` by monotonicity of the family.

Consequently a program choosing the constructor at every `h x` must
see the same detector there as at `h BOT`. Conversely name this one
detector and share the name through the construction. The criterion
quantifies over **every** program index, including bottom. It should
not be extrapolated to a restricted set of disconnected indices.

## Review

Use namespace `Hstar.Observation.Completion.Reflection.FirstOrder.Restriction.Sections`.
The statements are `proof`, `criterion` and `obstruction` in
[SectionProof](../Hstar/Oracle/SectionProof.lean). See also `builds`,
`assemble_key`, `intro_iff`, `domain`, `inverse`, `rebuild`, `order`,
`uniform_iff` and `density`.

```sh
lake build Hstar.Oracle.SectionProof
lake env leanchecker Hstar.Oracle.SectionProof Hstar.Oracle.SectionUniform Hstar.Oracle.SectionOrder Hstar.Oracle.SectionInverse Hstar.Oracle.SectionProgram Hstar.Oracle.SectionRestriction
```
