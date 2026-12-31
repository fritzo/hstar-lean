# Where comparison search stops

Two types can each admit a single comparison for reasoning about
functions, yet their intersection can defeat even countably many
comparisons and an arbitrary completed witness. This holds with any
fixed completed programs available as oracles. There is also a
positive result. One universal equality guard suffices for the
example. Keep a binder for the hard cases.

This is a limit on **uniform correctness for all completed inputs**.
It gives no lower bound on translating finite proofs or on the cost of
discovering a particular theorem. It sharpens the question about
[native interpretation](native-interpretation.md).

## The counterexample

Take two programs `u` and `v` whose equalizer is the set of names of
natural number streams. A name is a program returning a numeral on
every numeral. Its behavior elsewhere is unconstrained. The
[stream check](../Hstar/Oracle/StreamWitness.lean) compares the
original outputs with their casts and verifies totality.

Write `hd` for first projection, `pair` for pairing, `I` for identity,
`K a` for the constant function with value `a` and `∘` for composition.
Use juxtaposition for application. Define two retractions.

```text
p z = pair (hd z) (u (hd z))
q z = pair (hd z) (v (hd z))
```

Both are idempotent. They even satisfy `p ∘ q = p` and `q ∘ p = q`.
Asking whether a program `g` returns `I` on every fixed point of `p`
is just `g ∘ p = K I`. The same holds for `q`. But on their common
fixed points, setting `g = f ∘ hd` asks precisely

```text
for every x,  u x = v x  implies  f x = I.
```

[Discovery.finite_separation](../Hstar/Oracle/FiniteIntersectionLimit.lean)
gives finite terms for both retractions. The proof uses a classical
choice of syntax for known definable behaviors. It supplies no size
bound. [Discovery.misses](../Hstar/Oracle/StreamSearchLimit.lean)
shows that verification of all true instances fails even with the
powerful resources described below. A counterexample is much easier
to certify. Supply one `x` passing the guard and failing the conclusion.
[Discovery.escape](../Hstar/Oracle/StreamCountertests.lean) shows that
no fixed countable suite of genuine stream inputs suffices to catch
every failure.

There is a useful positive side condition. **Commuting** idempotents
have observable intersection by precomposition with their composite.
See [TraceTest.commute](../Hstar/Oracle/ObserverPullback.lean).
The two absorptions in the counterexample would force the
retractions to be equal if they commuted.

## What counts as a verifier

The verifier may vary its behavior with the input through arbitrary
completed programs. `Discovery.Local D` requires that the truth set
of predicate `D` after any such program on canonical tables of
paired number streams is Borel. A Borel set is obtained from open
sets by complements and countable unions. A canonical table represents
a stream by a fixed supremum of finite approximations. An open set
of streams admits a finite prefix witness at each member.

[ComparisonSearch](../Hstar/Oracle/ComparisonSearch.lean) proves closure
under program substitution, negation and countable conjunction and
disjunction. Atomic comparisons of completed program outputs qualify.
This includes both signs of order and equality. Fixed applications of
a completed oracle are allowed. A new primitive judgment on the varying
input requires its own locality check.

`Discovery.Positive D` allows one arbitrary completed witness `y` and
a local verifier of `pair x y`. Countably many possible proof shapes
can be included in the local check. For any such **sound** system for
the stream property, some true instance has no certificate, even if we
offer every completed witness. We quantify over completed programs
provided uniformly to all instances. Encoding the answer by an
unrestricted external transformation of the particular input would
change the hypothesis.

## Why there is an exact boundary

A witness can be described by a stream. Projecting a Borel set along
a stream coordinate gives an analytic set. The converse construction,
using equation witnesses for analytic sets, gives three equivalences
on the entire completion. Write `D` for a predicate and `f,g` for
fixed completed programs which may depend on the predicate.

| Condition | Equivalent presentation |
|---|---|
| `Positive D` | For some `f,g`, membership of `x` means some `y` makes `f (pair x y) = g (pair x y)`. |
| `Positive` for the complement of `D` | Membership is absence of a solution to one equation, the first level of [ranked reflection](../Hstar/Oracle/ReflectionLevels.lean). |
| `Local D` | Both `D` and its complement are positive. |

[WitnessSearch](../Hstar/Oracle/WitnessSearch.lean) uses separate
tracks for the input and the witness and restores the input on numerals
before testing. [WitnessNormal](../Hstar/Oracle/WitnessNormal.lean)
pulls the predicate back along a decoder onto all completed programs,
then packs a validated stream name and the equation witness together.
[PositiveReflection](../Hstar/Oracle/PositiveReflection.lean) gives the
second row. [LocalVerification](../Hstar/Oracle/LocalVerification.lean)
uses Suslin's theorem for the last row. All are semantic existence
results. There is no effective compilation claim for arbitrary Borel
verifiers.

[StreamDiagonal](../Hstar/Oracle/StreamDiagonal.lean) gives a set
with analytic complement that is itself nonanalytic. The
[stream arrow](../Hstar/Oracle/StreamArrow.lean) realizes it by the
universal property above. A positive verifier would make this set
analytic by projection. This also explains why adding any fixed
continuous observer from this completion cannot suffice.

## Review

The namespaces are `Hstar.Observation.Completion.Discovery` and
`Hstar.Observation.Completion.TraceTest`.

```sh
lake build Hstar.Oracle.FiniteIntersectionLimit Hstar.Oracle.LocalVerification Hstar.Oracle.ObserverIntersectionLimit
lake env leanchecker Hstar.Oracle.StreamSearchLimit Hstar.Oracle.WitnessNormal Hstar.Oracle.LocalVerification Hstar.Oracle.FiniteIntersectionLimit
```
