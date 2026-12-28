# Church induction and order tests

The polymorphic Church cast gives a finite failure test for Scott closure.
The same cast lets a single experiment reflect the order of arbitrary
cast inhabitants. Adding two Scott data checks characterizes the ordinary
numerals. An impredicative interpretation of System F quantifying only
over comparisons between programs recovers exactly those numerals and
the corresponding three equations for numerical endomorphisms.

These are results about the observation completion and pure programs.
The comparison model uses semantic choice for type names. It does not
supply a finite Horn presentation of impredicative type formation or an
interpretation of second-order arithmetic by such rules.

## One test for every invariant

Write `N` for the raw Church cast, `I` for identity, `BOT` for divergence,
`TOP` for error, and `V f x` for the least `y` above `x` with `f y ≤ y`.
Application associates to the left. In the notation of the pair constructor
`A`, the cast transports an iterator along all pairs `r,s` with
`r ∘ s ≤ I`, where `∘` denotes composition.

```text
N c g x = ⋁ r (c (s ∘ g ∘ r) (s x))
```

The join ranges over those pairs. This is the cast for the type
`∀X. (X → X) → X → X`. Theorem `Church.induction_iff` gives

```text
N c I BOT = BOT    iff    c ≤ V
                   iff    for all f,x,  f x ≤ x  implies  c f x ≤ x.
```

The observation is exactly the annihilator of `V` applied to `c`.
On failure it returns `TOP`. Moreover, `N V = V`, and `V` is greatest
among the cast inhabitants satisfying the bottom test. The cast matters.
The untyped iterator sending `f,x` to `f BOT TOP` passes the uncast test
and violates the bound at the constant function returning identity.

The proof uses the finite Church tree cover from
[TreeRepair](../Hstar/Church/TreeRepair.lean). Every successful observation
of a cast output has a witness tree below it. Identity at bottom detects
an error leaf at any depth. All trees without such a leaf are bounded by
`V`, even when the step does not preserve joins. Conversely, to test
`N V I BOT` use `s BOT` as an invariant for `s ∘ I ∘ r` in each transport.
Approximation extends the result to arbitrary completed inputs.

Write `K x` for the constant function with value `x`. Since
`V f BOT = Y f`, the least fixed point of `f`, the same test gives
`N (K ∘ h) I BOT = BOT` exactly when `h ≤ Y` (`Church.test_Y`).
These tests certify upper bounds. Divergence itself passes both.

## One experiment reflects all observations

Write `D c = c INR K`, where `INR` is Scott successor and `K` is Scott zero.
Write `E` for the recursive fold from Scott to Church data.
`Church.roundtrip` and `Church.reflect` give

```text
E (D (N c)) = N c
N a = a  and  N b = b    imply    (D a ≤ D b  iff  a ≤ b).
```

On a finite tree the fold preserves the position of every join, including
ones under successors. Composing an observation with the round trip and
using the tree cover proves the reverse inequality on arbitrary outputs.
In particular a total decode pins down a unique program, even though the
cast by itself also admits partial, infinite and nondeterministic data.

Let `T` be the Scott numeral closure and `Q` its termination test as in
[TestableNat](../Hstar/TestableNat.lean). A completed value `c` is an
ordinary Church numeral exactly when

```text
N c = c       T (D c) = D c       Q (D c) = I.
```

For functions write `G f = natGuard (f ∘ E)`, restricting the input to
finite Church numerals. The three conditions become

```text
G (N ∘ f) = G f
G (T ∘ D ∘ f) = G (D ∘ f)
G (Q ∘ D ∘ f) = G (K I).
```

Theorem `Church.total_iff` proves both directions for every completed
function. The equations constrain the original outputs, so a decoder
cannot conceal a malformed implementation.

## Quantification over comparisons

A test is two completed values `p,q`. It relates pure behaviors `x,y`
when `p x y ≤ q x y`. Such a relation can be empty, unlike any nonempty
kernel of a monotone zero test, which contains bottom. The model ranges
over all tests at a type quantifier. At an arrow it requires the two
functions to send every related input pair to related outputs.

The key lemma `OrderTests.separation` gives a single test whenever every
excluded pair can be separated by some test that accepts the relation.
Pure behaviors are countable. Choose one separating test per excluded
pair, use the finite numeral guard to require every chosen comparison,
and store the two families in the completion. This proves closure under
arbitrary intersections. An arrow violation also has a separating test,
obtained by precomposing the result test with evaluation at the offending
arguments. The input relation need not itself have a name for this step.
The argument does not enumerate arbitrary points of the completion.

Hence every type, including a quantified one, has a test name and can
be substituted at a quantifier. `OrderTests.fundamental` verifies all
six erased combinatory rules from [Certificate](../Hstar/SystemF/Certificate.lean).
The type `∀X. X` has no related pair. At the Church type the only related
pairs are two copies of one ordinary numeral. For this last result an
explicit finite test suffices for each experiment `f,z`. Its right input
must be a Scott numeral `n`, and its left input must equal `E n f z`.
This graph contains the initial pair and is preserved by the simultaneous
step. The Scott experiment therefore forces every other experiment to
use the same count. Reversing the comparison's arguments handles the
other program. This proof needs no arbitrary orbit relation as a type
argument.

`OrderTests.endo_iff` identifies self-relatedness at the numerical
function type with the three guarded equations. `OrderTests.canary`
derives them for every closed, erased System F numerical endomorphism.

## The cost of a name

The choice in the separation argument cannot in general be replaced by
a uniform program. Even the arrow into the empty relation would have to
recognize failure of `TOP ≤ u`. This holds at every proper element of a
chain with supremum `TOP`, then fails at the limit. A comparison of two
continuous outputs holding along the chain must still hold at the limit.
See `OrderTests.no_arrow_program`. This obstruction concerns this interface
to arbitrary names. It leaves open a calculus acting directly on judgments.

## Verification

The modules are `Hstar.Oracle.ChurchInduction`, `Hstar.Oracle.ChurchReadback`,
`Hstar.Oracle.OrderTests` and `Hstar.Oracle.OrderSystemF`.
Run `lake build Hstar.Oracle.OrderSystemF Hstar.Oracle.ChurchInduction`
and `lake test`. The theorem namespaces above are relative to
`Hstar.Observation.Completion`.
