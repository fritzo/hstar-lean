# Data formation by ordinary equations

One initial unary proof suffices for the guarded translation from
[full second-order arithmetic](source-arithmetic.md). Three initial
equations replace the other three proof facts. With the original
exports this trade is exact, even for deductions that repeatedly
identify programs. The proof of
[Formation.exact](../Hstar/Oracle/FormationRun.lean) compares all
derivable equations and all unary proof keys.

## The equations

Seed membership, stability under the constructor and local decoding
all use ordinary equality of programs. Let `z` be the seed, `s` the
constructor, `k` the decoder, `G` the comparison guard and `t` the
diagonal test from the [guarded presentation](guarded-arithmetic.md).
Use the following abbreviations. Here `∘` is composition and juxtaposition
is application.

```text
C f x y = f y x        I x = x
K x y   = x            R x u v = v x
L       = C G ∘ t      B = C I
```

The domain test at `x` is `L x = B x`. The
[three initial equations](../Hstar/Oracle/FormationInitial.lean) are

```text
L ∘ K z     = B ∘ K z
G (L ∘ s)   = G (B ∘ s)
G (k ∘ s)   = G R
```

The last equation also appears in the original orbit certificate.
The original background conversion of the decoder at the seed
remains in force. The second equation says `s` preserves the domain.
No condition is placed on how `k` or `s` behaves on other inputs.

## Why the exchange is exact

The old system derives each new equation before using any new
hypotheses. It exports the old seed fact globally and the other
two on the generated data. Conversely, equality substitution
recovers the judgments in any logic satisfying the evaluation
laws. [Formation.derive](../Hstar/Oracle/FormationReduce.lean)
uses the smaller calculus directly, without assuming the old
rules for generated data. Thus [Formation.small](../Hstar/Oracle/FormationSmall.lean)
has only the final induction fact. The common logical rules,
including comprehension, stay in place.

The comparison assumes the [five import laws](feedback.md#what-can-be-removed).
Every run starts with the three equations and can subsequently record
only equations. In one direction `Run.standard` prefixes a proof of
the initial equations and replays subsequent steps. In the other,
`replay` uses the initial equations from the start, reconstructing
each import when needed. The two runs may use different congruences
at intermediate stages. No claim about equality of bounded searches
follows.

## Two presentations

The three specialized exports retain exact equivalence.
Alternatively, [Formation.simulate](../Hstar/Oracle/FormationSource.lean)
uses [one pointwise export](pointwise-restrictions.md) with its
extra equations and unary certificates to recover every consequence
of the six original exchanges over the same enlarged background.
[Formation.one_fact](../Hstar/Oracle/FormationSource.lean) checks
translation and truth for this latter system, with arbitrary free
parameters and the two orbit conditions. These Lean names are
relative to `Hstar.Observation.Completion.Reflection.Feedback`.

The remaining induction fact expresses a uniform theorem about a
predicate shared across all inputs. A [closure law and a contextual
comparison](seeded-closure.md) now recover that uniformity.

```sh
lake build Hstar.Oracle.FormationSource
lake env leanchecker Hstar.Oracle.FormationReduce Hstar.Oracle.FormationRun Hstar.Oracle.FormationSource
```
