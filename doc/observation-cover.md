# An observer forces uniform bounds on a countable cover

One program comparing functions on a domain limits which sequences
that domain can represent. In a full countable product with readable
coordinates, all but finitely many factors must be compact for countable
covers by program tests. This applies to every representation with the
stated reading operations, including ones with multiple names per point.
The proof uses no computability hypothesis.

## The cover

Let `X` be a set of completed programs, `≤` information order, `BOT`
the least program and `TOP` the greatest. Call a test live when it
returns a value other than `BOT`. Suppose there is an observer `r`.

```text
r f ≤ r g    iff    for every x in X, f x ≤ g x
```

There are countably many regions covering `X`, fixed independently
of any subsequent experiment. Every increasing sequence of tests
eventually live at each member of `X` is uniformly live at a single
finite stage on each region. The stage can depend on both the sequence
and the region. The hypothesis concerns the whole domain, so this
does not assert compactness of the individual regions.

Here is the construction. Write `N x` for the greatest program vanishing
at `x` and `K TOP` for the constant greatest program. For each member
`x`, some finite test distinguishes `r (K TOP)` from `r (N x)`, returning
a live result on the former and `BOT` on the latter. There are only
countably many such tests. After precomposing with `r`, each such
test `p` defines a region of points satisfying `p (N x) = BOT`.

Apply `DIV` to each stage of the experiment to turn live outputs into
`TOP` and leave `BOT` alone. The supremum agrees with `K TOP` throughout
`X`, so `p` is live on it. By continuity `p` is live on some stage.
That stage cannot vanish at any point of the region, since vanishing
there would put it below `N x`.
See [Cover.probes](../Hstar/Oracle/ObservationCover.lean) and
[Cover.decompose](../Hstar/Oracle/ObservationBounds.lean).

## Consequences for products

For a sequence of countable covers take finite prefixes, joining
their tests. At position `n`, choose a prefix long enough for each of
the first `n` regions. Every point then passes the chosen tests at
all sufficiently large positions. In particular, when exactly one test
per position is live at each point, a single sequence eventually bounds
every sequence of successful indices. This rules out arbitrary
sequences of natural numbers.
See [Cover.eventual](../Hstar/Oracle/ObservationDiagonal.lean) and
[Cover.bounded_readings](../Hstar/Oracle/ObservationLimit.lean).

A factor is compact for these covers if each countable family live
somewhere at every point has a finite subcover. Suppose that from
a nonempty `X` we can read an element of each factor by a separate
program, and that every choice of all the elements occurs. Pull back
a bad cover at each noncompact position. The prefix bounds above allow
us to choose a missed element independently at each such position.
Reading those choices from one point shows there can be only finitely
many noncompact positions.
See [Cover.compact_tail](../Hstar/Oracle/ObservationProduct.lean).

[Finite lists](observed-lists.md) over any inhabited element type
are a concrete noncompact factor. Use the finite stages of the
termination check. Every finite list passes eventually, but a list
of length `n` still fails at stage `n`. This is compatible with a
single observer for the lists themselves.
