# Eleven unary clauses over the program algebra

[Single.localJoin_arithmetic](../Hstar/Oracle/SingleLists.lean)
translates every proof of [full second-order arithmetic](source-arithmetic.md)
into a finite Horn deduction. It also checks truth of translated
consequences under every assignment, including deductions which use
[equality feedback](mixed-equality.md). A [two-variable variant](two-variables.md)
reads the projections of a proof. The existence law describes a local
property of joins. Neither the rules nor the program constants in
them refer to numbers, data constructors, formula ranks or a chosen domain.

## Reading the rules

One unary predicate `Proof` suffices. `Proof(z)` says the program `z`
pairs two propositions at each environment and the first entails the
second. Both must be formed, meaning they have an interpretation at
every environment. Write application by juxtaposition, associating left.

* `x[y]` denotes composition. Write `x & y` for the program returning
  the pair of outputs at each input and `x·y` for pointwise application.
  Write `p ⊢ q` for `Proof(p & q)` and `ok p` for `p ⊢ p`.
* `I` is identity, `K x` the constant returning `x`, `h,t` projections
  and `pack = h & t`. Set `L = h[h]`, `D = t[h]`, `keep x = x & t`.
* `eq(x,y) = K[x & y]` expresses equality of outputs. Write `BOT,TOP`
  for the least and greatest programs. Set `F = eq(K BOT,K TOP)`.
* `R q` rejects every witness to `q`. At environment `e` it returns
  `K (K (λx. q (pair x e)))`. Write `N q = R (q[t])` for negation.
  See the [decoding theorem](flat-logic.md).
* Set `E = eq(L,D) & eq(t·L,t·D)`. Its two components express that
  equal inputs give equal outputs under a common function.
  The closed program `G` is defined below.

```text
ok p                          ⇒ eq(L,D) & N (N (p[keep D])) ⊢ p[keep L]
                              ⇒ Proof(E)
Proof(z), Proof(E[x])         ⇒ Proof(z[x G])
p ⊢ q, q ⊢ u                  ⇒ p ⊢ u
ok p, ok q                    ⇒ p & q ⊢ p
ok p, ok q                    ⇒ p & q ⊢ q
p ⊢ q, p ⊢ u                  ⇒ p ⊢ q & u
p[t] & q[pack] ⊢ F            ⇒ p ⊢ R q
ok q                          ⇒ (R q)[t] & q[pack] ⊢ F
A ⊢ A[b]                      ⇒ p ⊢ eq((Y b)[L], (Y b)[D])
ok q                          ⇒ request q ⊢ F
```

The first line is [classical substitution](classical-substitution.md).
In [induction](three-variables.md), `Y b` is the least fixed point of
`b` and `A` depends on `p`. On input `f` it asserts that every `x`
satisfying `p` has `f (L x) = f (D x)`. The [last rule](local-joins.md)
denies the failure of existence of a name for the predicate given by
`q`. This name bounds every satisfying program. At any point exposed
by a test, lying below the bound implies satisfaction. [LocalJoin.request](../Hstar/Oracle/LocalJoinClauses.lean)
gives the expansion.

## Why substitution and reflexivity follow

A [single generator](../Hstar/Oracle/SinglePoint.lean) works in any
combinatory algebra. Let `S` implement pointwise application and `J`
denote the join program. All three basis elements occur on one orbit.

```text
G x = x I K K J S

G G = S
G S = K
G K = J
```

Use the composite of five maps passing fixed arguments to define
`G` literally. The three equations use only the computation laws for
identity, constants and substitution. No equation for join is needed.
Thus application of copies of `G` generates every term.

The [search](../scripts/single_generator.py) tried words of at most
five arguments over `I,K,J,S` and all six orders for the three
outputs. With 64 head reduction steps per test, the sole hit was
`IKKJS` with outputs `SKJ`. Lean checks the successful reductions
independently. This bounded test gives no minimality theorem.

Call a substitution available if every proof can be precomposed with
it. Identity is available, as are composites of available substitutions.
If `x` is available then `Proof(E[x])` follows from the ground fact.
The third rule makes `x G` available. The programs of this last form
already contain `G` and are closed under application, since
`u (v G) = (u[v]) G`. This proves [arbitrary substitution](../Hstar/Oracle/SingleAction.lean).

Specializing the common function in `E` to identity gives formation of
all equality tests. For a formed `p`, use induction with `b = I`.
The hypothesis reduces to formation of `A`. Since `Y I = BOT`, this
gives `p ⊢ eq(BOT,BOT)`. Apply `E` with both inputs `BOT` and the
function ignoring them and returning the environment. This gives
[reflexivity](../Hstar/Oracle/SingleSeed.lean) under `p`.

## Scope of the comparison

[Single.exchange](../Hstar/Oracle/SingleEquivalence.lean) preserves
all finite deductions of the preceding logical and induction rules
even with additional rules. [Single.shape](../Hstar/Oracle/SingleLists.lean)
checks that only transitivity and conjunction introduction use three
variables. All variables occur in premises. Each row has at most two inputs.

| Existence rule | Unary clauses | With computation, six equations and equality feedback |
| --- | ---: | ---: |
| [Local joins](local-joins.md) | 11 | 20 |
| [Carrier](carrier-equations.md) | 11 | 20 |
| [Annihilators](annihilators.md) with separation | 12 | 21 |
| [Double orthogonality](orthogonality.md) with separation | 12 | 21 |

[Single.local_of_algebra and Single.vanish_of_algebra](../Hstar/Oracle/SingleBasis.lean)
give the lower bounds for the local join and annihilator variants over
any [background algebra](background-laws.md) even without equality
feedback. With feedback, [SingleDeletion](../Hstar/Oracle/SingleDeletion.lean)
checks soundness of all ground deductions for each variant and carries
the [separation counterexample](separation-deletion.md) over to the
shorter annihilator list. Deleting that clause loses the particular
translation of comprehension for nonzero numbers.

These counts assume ordinary equality congruence. They give upper bounds.
Generating substitutions by repeated composition can require large
intermediate programs. A search engine might benefit from keeping
direct substitution, equality formation and reflexivity as shortcuts.

```sh
python3 scripts/single_generator.py
lake build Hstar.Oracle.SingleBasis Hstar.Oracle.SingleDeletion
lake env leanchecker Hstar.Oracle.SingleBasis Hstar.Oracle.SingleDeletion
```
