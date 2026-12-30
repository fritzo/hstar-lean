# One argument for comprehension

One Horn rule with a single variable gives comprehension on every
[carrier defined by two equations](carrier-equations.md). We use
the environment of the query to bind both carrier parameters.

## The rule

Write `p ⊢ q` for the unary predicate on the pointwise pair of
programs `p,q`. This entails that each program gives a proposition at
every environment and the first implies the second there. Let `F` be
false and write `ok q` for `q ⊢ q`. Use ordinary order for membership.

```text
ok q   ⇒   request q ⊢ F
```

Read the environment as an observer `P`, a switch parameter `w` and
the remaining input `e`. Write `D(P,w,x)` for the two carrier equations
on datum `x`. The request denies the existence of a name `y` such that

```text
for every x,  D(P,w,x)  implies  (x ≤ y  iff  q (pair x e)).
```

In the conclusion this denial implies false. The witnesses may vary
with all three inputs. The construction supplies no continuous choice
of `y`. The rule asks only for a formed query.

## Why quantifying the parameters works

[Parametric.field](../Hstar/Oracle/ParametricField.lean) is a fixed
finite program. It reads the two parameters from behind the two bound
variables `x,y`. Every input has projections, including inputs outside
the range of pairing. [Uniform.reads](../Hstar/Oracle/ParametricMeaning.lean)
proves exactly which predicate the program represents on every input.
[Uniform.model](../Hstar/Oracle/ParametricModel.lean) proves the rule
sound, using the join of a subset of the carrier in the completion.

Conversely, to choose particular programs `P,w`, compose the sequent
with the function taking `e` to `pair P (pair w e)`. The substitution
passes under both binders.
[Uniform.request_dot](../Hstar/Oracle/ParametricRequest.lean) computes
the resulting *program equality* in the syntactic quotient.
[Uniform.recover](../Hstar/Oracle/ParametricRequest.lean) then gives the
whole two-parameter rule.

This trades a premise mentioning two independent programs for a fixed
piece of code in the conclusion. Applying comprehension to a particular
carrier may still need several intermediate applications for substitution.
Rule arity alone cannot tell us whether this improves discovery in a
finite graph.

```sh
lake build Hstar.Oracle.ParametricModel
lake env leanchecker Hstar.Oracle.ParametricRequest Hstar.Oracle.ParametricModel
```
