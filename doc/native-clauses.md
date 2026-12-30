# Direct order as membership in fourteen unary clauses

The [native rules](../Hstar/Oracle/NativeClauses.lean) give the
same source arithmetic lower bound as the
[universal boxed rules](universal-clauses.md), with one change to the
comprehension row. The new certificate has a single equality in its
conclusion. Its shape guarantees linear use of the datum. The name
of a subset is now the join of the actual points. See the
[switch equation](switch-equation.md) for the mathematical argument.

## How to write the replacement row

Keep the notation and the thirteen other rows of the
[universal list](universal-clauses.md#the-list).
For a guard `d`, switch arguments `w` and predicate `q`, use

```text
d[t] & d[h] ⊢ eq(inspect (use w), C[h]), ok q  ⇒  R (agreement(d,q)) ⊢ F

C x f             = f x
use w x y         = x (h (w y)) (t (w y))
inspect m e f     = m x y (f x) (m x x (f y) BOT)
                    where x = t e and y = h e
```

At `pair p e`, `agreement(d,q)` states that for all `x` satisfying
`d`, `x ≤ p` agrees with `q (pair x e)`. The formula compares
the join of `x` and `p` with `p`. A true conclusion requires a name
for every environment. It does not compute names from predicates.
The [two auxiliary programs](../Hstar/Oracle/SwitchCases.lean)
are closed terms, so naming them requires only nullary functions.

## Two equivalent choices for substitution

[Flat.Native.arithmetic](../Hstar/Oracle/NativeGround.lean) uses
ordinary substitution. [Flat.Native.Bound.arithmetic](../Hstar/Oracle/NativeBound.lean)
uses the [packed range restriction](universal-clauses.md#a-range-restricted-alternative).
Both translate every [source proof](source-arithmetic.md) with no open
assumptions to a finite derivation. Every derivable translation is
true under every assignment. In the second variant all conclusion
variables occur in unary inputs. There are at most two inputs and four
variables in any clause, with no equality premises. Both use the
same eight background equations and congruence.

`Flat.Native.Bound.all_keys` proves agreement between the two choices
on all ground keys, even outside the image of the translation.
This comparison is for unbounded derivability. It does not compare
the costs of finding proofs in a finite database. The equivalence
concerns substitution alone. Whether a given carrier admits an
appropriate switch is a separate issue.

```sh
lake build Hstar.Oracle.NativeBound
lake env leanchecker Hstar.Oracle.NativeGround Hstar.Oracle.NativeBound
```
