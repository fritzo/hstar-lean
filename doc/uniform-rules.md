# Full arithmetic with one input to comprehension

[Flat.Uniform.Feedback.short_arithmetic](../Hstar/Oracle/UniformFeedback.lean)
translates [full source arithmetic](source-arithmetic.md) to ground
derivations. A derivation of a translated statement implies its truth
at every assignment. All new relational facts use one unary predicate
on ordinary programs. No particular numeral or datatype occurs in the
rules.

## The resulting list

Start with the [fourteen clauses](universal-clauses.md). Make two changes.

1. Replace certificate and collection by the single
   [parametric comprehension rule](parametric-comprehension.md).
   The [literal clause](../Hstar/Oracle/UniformClauses.lean) reads the
   observer and switch from the environment.
2. Use the [restricted substitution rule](../Hstar/Oracle/BoundUniversal.lean).
   Write `T` for rejection of false and `G` for the
   [fixed generating program](../Hstar/Oracle/PointBasis.lean).
   A sequent `p ⊢ q` is a unary fact on the pointwise pair `p & q`.
   Write `eq(x,y)` for equality of outputs and `p[z]` for composition.
   The rule reads

```text
p ⊢ q,  T ⊢ eq(x,x) & eq(y,y)   ⇒   p[x y G] ⊢ q[x y G].
```

Every program can be generated starting at identity using the operation
taking `x,y` to `x y G`. The second premise can be derived as part of
that generation. [Uniform.Bound.all_keys](../Hstar/Oracle/UniformBound.lean)
checks that the restriction preserves all unary conclusions.
Every clause has at most four variables, each present in an input.
There are at most two inputs, both unary.

Use application congruence, the two usual computation rules for
substitution and constant functions, and the
[six closed equations](short-basis.md). Add one optional
[equality export rule](mixed-equality.md) to reuse unconditional
equations in the ordinary program algebra. This gives twenty-three
rules counting computation. `Uniform.Feedback.arithmetic` uses the
longer spellings of the closed equations and
`Uniform.Feedback.short_iff` checks the equivalence on every fact.

This is a theorem about unbounded derivability. Generating a program
by `x y G` could require many intermediates, and the fixed code in a
comprehension request may be costly. Comparing this version with
[explicit certification](native-clauses.md) needs full saturation.

```sh
lake build Hstar.Oracle.UniformFeedback
lake env leanchecker Hstar.Oracle.UniformBound Hstar.Oracle.UniformFeedback
```
