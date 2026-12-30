# Feeding theorems back into program equality

One extra implication makes unconditional equality proofs available to
ordinary congruence. Its converse is derivable. This works with
[the direct membership rules](native-clauses.md) and with further
extensions of that theory.

## The rule

Write `eq(f,g)` for equality of the outputs of two programs,
`K` for constant formation, `BOT` for the least value and
`T = eq(K BOT,K BOT)` for the true guard. Store `p ⊢ q` as a unary
fact on the pointwise pair of programs as [before](universal-clauses.md).

```text
T ⊢ eq(f,g)   ⇒   f = g
```

In [Flat.Exchange.rules](../Hstar/Oracle/MixedExchange.lean) this
is the only extra rule. The list has fourteen clauses concluding
unary facts, one concluding equality from a unary fact, six closed
equations and two computation schemes. The computation schemes
and equality congruence are ordinary combinatory logic. The six
closed equations are [listed separately](../Hstar/Oracle/AuditLocalBasis.lean).

[Mixed.Derives](../Hstar/Oracle/MixedRules.lean) allows a proved
equation to rewrite arguments of arbitrary applications and terms in
unary facts. The [soundness proof](../Hstar/Oracle/MixedModel.lean)
is by induction over this combined derivation. In particular, no proof
may justify a merge by assuming the result of the merge.

## Two exact results

[Flat.Exchange.exchange](../Hstar/Oracle/MixedImport.lean) gives
both directions for *derivability*, under any further additions to
the list. The reverse direction first derives `T ⊢ eq(f,f)` and
then uses congruence. This avoids a separate import clause.

[Flat.Exchange.exactly](../Hstar/Oracle/MixedNative.lean) identifies
the meaning of a translated source formula with its truth under
every assignment. `Flat.Exchange.arithmetic` gives a proof translation
for [full source arithmetic](source-arithmetic.md) and semantic
soundness of the resulting system. `arithmetic_of` permits further
rules under the explicit hypothesis that each is valid for the same
interpretation. The purely syntactic exchange theorem does not impose
that hypothesis.

```sh
lake build Hstar.Oracle.MixedImport
lake env leanchecker Hstar.Oracle.MixedExchange Hstar.Oracle.MixedImport
```

## Guarded equality is already exchangeable

A proof about all data can merge two programs too. Let `R` be the
[callback stream](loop-streams.md) for Scott constructors, `C x f = f x`,
and `d` the guard comparing `λf. R f x` with `C x` at each point
`x`. Then both implications below are derivable.

```text
d ⊢ eq(f,g)   ⇔   R f = R g
```

For the forward direction the guard itself is an invariant. Compare
the two streams using the constant callbacks with values `f` and `g`.
For the converse the guard lets us read the same position in the
two streams. [Loop.Callback.exchange](../Hstar/Oracle/OrbitMerge.lean)
proves the logical equivalence for any callback satisfying the stated
equations. [Flat.Exchange.orbit](../Hstar/Oracle/OrbitMergeExact.lean)
gives the result for actual finite derivations with merges.

[Flat.Exchange.shortcuts_iff](../Hstar/Oracle/OrbitMergeRules.lean)
proves that adding both implications as literal rules preserves every
derivable fact, including in a larger theory. This supplies an
experiment with a fixed logical strength. The general theory needs
no chosen datatype. These two optional shortcuts mention one chosen
carrier and can save the intermediate steps of the comparison proof.

```sh
lake build Hstar.Oracle.OrbitMergeRules
lake env leanchecker Hstar.Oracle.OrbitMergeExact Hstar.Oracle.OrbitMergeRules
```
