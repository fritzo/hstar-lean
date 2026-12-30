# Conjunction and a restricted disjunction using unique fixed points

The [uniqueness rules](unique-rules.md) support two ways of combining
recursions. Both are finite programs, and their test is always the same
unary relation. The first works on arbitrary completed inputs. The
second requires one operand to be a pointwise restriction.

## Independent equations

Write `U f` for existence of a unique solution to `f x = x`. Let
`N f` be its explicit negative partner and `Y f` the least solution.
Given programs `f,g`, the program `P(f,g)` returns the pair obtained
by applying them to the first and second projections of its input,
respectively. [WorkProductUnique](../Hstar/Oracle/WorkProductUnique.lean)
proves the following laws.

    U P(f,g)  ↔  U f and U g
    Y P(f,g)  =  pair (Y f) (Y g)

Every solution has pair shape because the program itself produces a
pair. This proof never assumes a general program is the pair of its
projections. The bundle `Fusion.products` uses three implications for
the first equivalence and one unconditional equation.

## An observed family

Let `r` be a pointwise restriction, meaning it compares functions
exactly on the inputs where it preserves evaluation. Let `B f` be
postcomposition by `f` and `∘` be composition. Then

    U (r ∘ B f)  ↔  U r or U f.

The restriction has a unique fixed point exactly when it observes
nothing. Otherwise two different solutions of `f` give two different
solutions by projecting the corresponding constant functions.
Conversely a unique solution determines every observed value.
See [WorkRestrictedUnique](../Hstar/Oracle/WorkRestrictedUnique.lean)
for this result and the sufficient condition for varying bodies.

## Signed clauses

The [mask](observer-fusion.md) `M p` observes inputs where `p`
vanishes. Its domain is inhabited exactly when `p` is strict, meaning
it preserves the least program. Thus uniqueness of
`W(p,f) = M p ∘ B f` expresses the implication from strictness of
`p` to uniqueness of `f`. These are the seven steps of
`Fusion.guarded`.

    Strict p, U W(p,f)   ⇒ U f
    N f, U W(p,f)        ⇒ NStrict p
    Strict p, N f        ⇒ N W(p,f)
    N W(p,f)             ⇒ Strict p
    N W(p,f)             ⇒ N f
    U f                  ⇒ U W(p,f)
    NStrict p            ⇒ U W(p,f)

For the fixed callback program `R`, the seed is observed.
`Fusion.live` gives `N R` and exchanges both signs of uniqueness
between `R ∘ B f` and `f`. See
[WorkUniqueLogic](../Hstar/Oracle/WorkUniqueLogic.lean).
With contraposition enabled, check for redundant plans within each
bundle. No claim of an unrestricted encoding of logic by uniqueness
is required.

```sh
lake build Hstar.Oracle.WorkUniqueLogic
lake env leanchecker Hstar.Oracle.WorkRestrictedUnique Hstar.Oracle.WorkProductUnique
```
