# Generating inputs and checking outputs

A partial image on the input side and an order bound on the output
side give a dependent function judgment by one ordinary comparison.
The asymmetry is necessary for this construction. The space of all
natural number streams admits an equation check, yet admits no such
partial image presentation.

## Two uses of a type

An input presentation `A` consists of a [test](dependent-tests.md)
`p` and an arbitrary program `a`. Its members are `a i` for parameters
`i` admitted by `p`, meaning `p i = I` where `I` is identity. This
covers the fixed points of an idempotent by using that program as
decoder and admitting every parameter. It also covers arbitrary images.
Dependent pairs use pairs of parameters, testing the second parameter
with the family chosen by the **decoded** first component.

Write `S` for substitution, so `S p f i = p i (f i)`, and `∘` for
composition. To compare functions on the members of `A`, compare the
results of the following observation in the ordinary information order.

```
observe A f = S p (f ∘ a)
```

An output presentation consists of programs `l` and `u`. Its members
`y` satisfy `l y ≤ u y`. A family takes an extra argument `x` on both
sides. Then a section `f` satisfies exactly

```
observe A (S l f) ≤ observe A (S u f)
```

Equality families can use equality here. Encoding equality by a single
inequality with swapped pairs is optional. When the input is given by
a bound instead, the general construction uses absence of a solution
to a counterexample equation. See `Bound.challenge_iff`.

## Three obstructions

The last obstruction applies even with the domain held fixed.

1. A family of input presentations with a successful parameter at
   `TOP`, the greatest index, has that same successful parameter at
   every index. This rules out presenting the proofs of `x = TOP`
   uniformly in `x`. It follows from a property stronger than mere
   monotonicity. Every nonzero program taking `BOT` to `BOT` takes
   `TOP` to `TOP`, where `BOT` denotes the least program.
2. Every bound is closed under nonempty directed joins. Negating the
   equation of equality to the limit from [the test example](dependent-tests.md)
   violates this condition. A dependent product into the empty type
   already expresses this negation when the domain varies.
3. Fix the domain of programs returning a numeral on every numeral.
   Require a proposed function to give a nonzero answer on every domain
   member. This defines **exactly the coanalytic properties of streams**
   under substitutions by arbitrary completed programs, for separated
   letters in a discrete Polish space. Here coanalytic means that the
   complementary streams form an analytic set, either empty or a
   continuous image of the space of natural number streams.

For the third result, failure has an existential equation witness, the
stream name where the answer vanishes. Conversely, enumerate the
exceptions by a continuous map. At input stream `s` return a program
that takes a proposed index stream `t` and looks for any mismatch
between `s` and the enumerated exception at `t`. This is an open
condition. Its selector returns `I` on a mismatch and `BOT` otherwise.

In particular the lower argument works for any fixed result predicate
accepting `I` and rejecting `BOT`, including exact equality to `I`.
The property of having only finitely many true bits is an instance
that no single comparison expresses. Consequently **no** test and
decoder generate exactly all the natural number stream names. Otherwise
comparing the observed function with the observed constant `I` function
would do it. This argument allows arbitrary completed tests and decoders.
It does not address other representations of streams up to quotient.

## Review

All four modules use `Hstar.Observation.Completion.Dependent`. Check
`Source.total_iff`, `Bound.sections_iff`, `Bound.challenge_iff`,
`no_top_family`, `no_product_bound`, `Baire.live_iff` and `Baire.no_source`.

```sh
lake build Hstar.Oracle.BoundLimit Hstar.Oracle.StreamArrow
lake env leanchecker Hstar.Oracle.TypeSource Hstar.Oracle.TypeBound Hstar.Oracle.BoundLimit Hstar.Oracle.StreamArrow
```
