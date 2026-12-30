# Comprehension by one refutation

Full comprehension needs only one conclusion for each query. The new
clause eliminates a variable ranging over the possible consequences
of a witness. The unbounded calculus derives exactly the same program
facts, by [Board.fixed_iff](../Hstar/Oracle/BoardExistence.lean)
at every valid alphabet. Bounded search can distinguish these rules.

## The rule

Use the [binary notation](binary-reflection.md) with `p |- q` for
entailment, `unit` for truth, `fail` for contradiction and `p[t]` for
precomposition by a program `t`. Write `[m,x]` for the key consisting
of a rank label and a query body. If `a = [m,x]`, set
`reject(a) = [K m,unc x]`, where `K` forms a constant and
`unc x e w = x (pair w e)`. This query asserts that every candidate
witness `w` fails in environment `e`.

In the original 27 clauses one specifies `a = agree(d,q)`, the check
that a single witness agrees with query `q` on data `d`. Keep the
level and agreement premises for `q` and replace the discharge clause

```
Level p.index, a[pack] |- p[tl]    => unit |- p
```

by the assertion

```
                                   => reject(a) |- fail
```

Here `tl` is the environment projection and `pack` reconstructs the
pair of projections. There is no assumption that every input is a
pair. This is a positive clause with a fixed form of conclusion,
using the same relations as before. The rule asserts existence and
provides no witness-generating combinator.

## Why this works

The proof uses the fresh-variable rule on a single pair of projections.
For any test `a`, [Core.reject_iff](../Hstar/Oracle/SequentExistence.lean)
identifies `p |- reject(a)` with `a[pack] |- (~p)[tl]`, where `~` is
negation. For one direction take `p = reject(a)` and discharge its
negation. For the other, a consequence of a witness also implies its
own double negation. The displayed equivalence then takes denial of
the consequence to rejection of all witnesses, which gives a
contradiction. The precise hypotheses are those of
`Sequent.Logic.existence_iff`. The argument recovers the eliminator
from existence and the ordinary logic. It does not infer existence
from fresh-variable reasoning alone.

## Strict complements

One rank suffices to assert the existence of a strict complement. In
the [32-clause extension](complement-masks.md) one may replace the
extra discharge clause by `reject(request(f)) |- fail`, retaining
ordinary ranked comprehension. The request has rank zero.
[Board.named_sound](../Hstar/Oracle/BoardSolvable.lean) verifies this
assertion in the completion. `Board.named_contains` recovers every
old derivation by first pulling back along `pack`. The reverse
inclusion for the raw request remains open. `Board.named_full`
translates full second-order arithmetic using the retained ranked rule.
