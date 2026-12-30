# A single equation detects every failed native rule

A collection of completed programs gives the right answer on every
[native law](native-validity.md) exactly when it retains a solution of
each solvable closed unary equation. We assume it contains the values of
all finite terms and is closed under application.

## One test in both directions

[Native.witness](../Hstar/Oracle/WorkChallenge.lean) is relative to the
chosen collection, including the entire completion. For each law `c`
the compiler returns a finite program `c.challenge`. Write `hd` and `tl`
for first and second projection. The counterexample test has one unknown
`w` ranging over that same collection.

```
hd (c.challenge w) = tl (c.challenge w)
```

The equation has a solution exactly when there is an assignment satisfying
every premise and falsifying the conclusion. The forward implication takes
the assignment from the first component of `w`. The reverse implication
packs the assignment once and supplies independent witnesses for the
literals in the second component. The compiler explicitly repacks the
projections before running its tests. Arbitrary inputs need not be pairs.

A signed literal requires a little care. Equations are already positive
tests. To witness disequality, swap the two sides in a pair and distinguish
the two orders by a single observer. [Native.finite_separator](../Hstar/Oracle/WorkFiniteSeparator.lean)
shows why restricting observers loses nothing. Approximate a separating
observer from below until one finite approximation is nonzero at the first
input. It still vanishes at the second. Postcomposition with the divergence
test takes that nonzero observation to the greatest program. Thus the
[compiled literal](../Hstar/Oracle/WorkRootTest.lean) can always use a
finite observer, even if the assignment itself requires completed programs.

[Native.accurate_iff](../Hstar/Oracle/WorkRetention.lean) proves necessity
too. For any closed term `t`, use the displayed equation with `t` in
place of `c.challenge` as the sole premise, and equality of the least and
greatest programs as conclusion. Accuracy on these denials suffices for
all signed laws. The constants here are finite closed terms. Allowing
arbitrary completed parameters from the collection would strengthen the
witness condition.

A countable accurate collection containing any prescribed sequence exists
by `Native.countable_test_set`. The proof uses witness retention from
[local reflection](../Hstar/Oracle/LocalReflection.lean). There is an
obstruction even to listing the zero tables uniformly.
[Native.no_arithmetic_list](../Hstar/Oracle/WorkTestTables.lean)
proves that in any enumeration of an accurate collection, the binary
relation “program number i vanishes on numeral j” cannot be arithmetical.
Otherwise testing closure under a computable graph and comparing the
enumerated zero sets at the root would decide a complete coanalytic
predicate by number quantifiers alone. This does not rule out particular
simple witnesses or effective search for proofs.

## A concrete conservative shortcut

[Native.absorb_proof](../Hstar/Oracle/WorkAbsorb.lean) gives an internal
derivation of the following rule's certificate from the core alone. Here
`⊔` denotes join.

```
x ≤ y     z ≤ x ⊔ y
-------------------
       z ≤ y
```

The first comparison gives equality of `x ⊔ y` with `y`. Transporting
both occurrences in the second comparison suffices. With the eight
bridges, `Native.absorb_safe` eliminates the shortcut, including each
reverse inference from failure of the conclusion and the remaining
premise. This is a three-variable exercise for the proof compiler, with
no claim about the value of deploying it.

Names are relative to `Hstar.Observation.Completion.Reflection.Work.Signed`.

```sh
lake build Hstar.Oracle.WorkRetention Hstar.Oracle.WorkAbsorb
lake env leanchecker Hstar.Oracle.WorkChallenge Hstar.Oracle.WorkAbsorb
```
