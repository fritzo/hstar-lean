# Canonical representatives put polymorphic endomorphisms back in the universe

There is a **finite observer code** containing exactly one representative
per typed equality class of polymorphic endomorphisms. The
[raw collection](polymorphic-order.md) admits no observer code.
The four-law Horn calculus proves existence of a representing type,
and separately the completed model validates an explicit term.

## What the representative does

An endomorphism `f` takes a type `r` and an element of `r` to an element
of the same type. Here `r` ranges over the fixed points of the
[observer classifier](observer-universe.md) `U`. Write `At r x` for
membership, `I` for identity, `E x g = g x` for evaluation, `S` for
pointwise application, `B` for composition `∘`, `C` for argument exchange,
and `≤` for information order. A type acts on an observer by choosing
the greatest extension of its values on members. Use that operation twice.

```
Q f z = U z (f (U z))
Q     = S U ∘ C B U
M     = E I ∘ U
```

First replace the type argument by the code it generates. Then restrict
the result at that code. The operator `Q` is increasing and idempotent.
It preserves typing, and even without typing hypotheses,

```
Q f = Q g   iff   for every code r and x in r, f r x = g r x.
```

So when one side is well typed at the polymorphic type, equality there
reduces to ordinary program equality after applying `Q`. In particular
the greatest program `M` and constant identity have the same canonical
form. `Normal.lower` and `Normal.identity_replay` establish these as
claims about formal derivability.

## What makes the canonical type small

The membership test splits into one bound and one pre-fixed point.
Define `T f z = U z ((U z I) ∘ f (U z))`. Then

```
f is an endomorphism and Q f = f    iff    f ≤ M and T f ≤ f.
```

For an endomorphism the extra normalization by `U z I` changes nothing
on members. The converse uses both tests. On a code `r` and member
`x`, the first test gives `f r x ≤ x`. Hence the result passes the
domain guard. The second test gives `r I (f r x) ≤ f r x`, making the
result a member. The characterization now follows by extensivity of `Q`.

Write `N a` for the test that returns bottom (`BOT`) below `a` and top
elsewhere, and `J` for join. By the [internal order test
theorem](internal-collection.md), a name of `M` exists. The code is

```
U (J (N M) ∘ C B T).
```

`Normal.proof` uses only the background of the
[four restriction equations](restriction-principle.md).
`Normal.unique` proves the representative property in every interpretation
retaining that background. The derivation of existence makes no claim
that a particular finite name of `M` is recognizable by these rules.

## Finding the actual finite name

The decisive step is to test only [singletons](singleton-arguments.md).
These carry both a value and its principal order test. In the completed
model,

```
f ≤ M   iff   for every x, f (single x) x ≤ x
f ≤ U   iff   for every x, f (single x) ≤ single x.
```

The singleton binder tests the first condition by joining the values of
`N x (f (single x) x)`. Applying the nonbottom detector to the join
yields the exact order test `N M`. For the second test let
`Z = E BOT ∘ U`. Using the two defining observations of membership,

```
f ≤ U   iff   Z ∘ f ≤ Z  and  M ∘ f ≤ M.
```

The same binder tests `f ≤ Z` by checking `f (single x) x = BOT`.
This gives finite terms for **both** `N M` and `N U` without a uniform
principal naming operation. `Normal.explicit` uses the first term to
certify the proposed representative code on the completion.

## Review

The `Normal` namespace is in
`Hstar.Observation.Completion.Reflection.FirstOrder.Family.Observer`.
See also `Spell.maximum_name` and `Spell.universe_name` in
`Hstar.Observation.Completion.Dependent.Domain`.
Run `lake build Hstar.Oracle.FamilyPolyEquality Hstar.Oracle.SingletonUniverse`.
