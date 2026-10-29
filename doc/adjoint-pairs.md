# Completeness for fixed elementary components

These are proved completeness cases, beyond the bounded search. They do not
yet give a decomposition of arbitrary admissible pairs.

## Greatest partners

Suppose application by r and s form an adjunction:

```text
r x ≤ y  iff  x ≤ s y.
```

Then `r ∘ s ≤ I`, and the unit inequality `I ≤ s ∘ r` gives both
maximality statements:

```text
q ∘ s ≤ I  iff  q ≤ r
r ∘ t ≤ I  iff  t ≤ s.
```

Consequently, if `(r,s)` is generated, every admissible pair with either
component fixed to r or s lies below that generated Church pair. This proves
its bound by the A candidate for all observations at once.

`AdjointPairs.lean` proves these statements and the adjunctions for six seeds:
`(I,I)`, `(BOT,TOP)`, `(W,joinArgs)`, `(C,C)`, `(lower,K)`, and `(push,pull)`.
Composition and both pre/post operations preserve the adjunction. Thus the
maximality result also applies to all pairs generated without the strictness
seed. No claim that all admissible pairs are adjoint is needed or justified.

For example, self-application and K form an exact admissible pair:
`(λx.x x) (K y) = y`. The theorem shows the whole Church pair lies below
`(lower,K)`. Its coverage is now proved, beyond the original search results.

## The strictness seed

`(DIV,BOT)` is not an adjunction. Both maximal-partner statements nonetheless
hold in the definable fragment:

```text
r ∘ BOT ≤ I  iff  r BOT = BOT  iff  r ≤ DIV
DIV ∘ s ≤ I  iff  s = BOT.
```

The second statement needs continuity. `StrictPairCompleteness.lean` proves
`fixed J = TOP`, whereas every finite bottom-based unfolding of J has a
failing all-BOT probe and hence is strictly below TOP. If s is nonbottom,
`s TOP` is observable. Fixed-point context approximation then makes `s q`
observable for some proper unfolding q. Admissibility forces
`TOP = DIV (s q) ≤ q`, a contradiction.

This makes the continuity requirement concrete. A largest nonbottom input
test cannot be assumed compact: TOP is already the supremum of this proper
chain. The same example demonstrates why a plain ideal completion need not
preserve fixed-point suprema.

## Remaining local decomposition problem

The two maximal-partner results now hold for every seed. They cover boundary
cases where a component is fixed, rather than arbitrary finite normal pairs.
The missing theorem must transform the finite interaction of an admissible
pair into these elementary moves, or find a finite observation for which
these moves are insufficient. In particular, the continuation and
projection/injection stress pairs are not covered by the fixed-component
results above; their bounded search coverage remains evidence only.
