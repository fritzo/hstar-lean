# Fixed points as a singleton type

The commuting fixed point rule can be erased from proofs, including proofs
using future rules. The local derivation uses the annihilator core, one
ordinary composition equation and one way to open the uniqueness premise.

## A small replay

Write `Y f` for the fixed point of program `f`, `I` for identity and
`K x` for the constant function returning `x`. Composition is written
`g ∘ f`. A sequent `p |- q` is a single positive unary assertion in
the calculus. Here both sides are equations at the shared argument.

* Assume the two-variable law `f ∘ K x = K (f x)` and the one-variable rule
  `UNIQUE f => (f = I |- I = K (Y f))`. The right side is
  `Work.Fixed.solve f`. Its intended meaning is that every fixed point
  equals `Y f`. The rule is sound by `FixedType.expose_ok`.
* Pull the sequent back along `K x` and use the law. Given `f x = x`,
  the left side follows by equality exchange. Cut gives the right side.
  Evaluate at `K` to discard the constant wrapper. This is
  `FixedType.evaluate` and `FixedType.solve`.
* Beta reduction alone gives `f (Y f) = Y f`. If `g ∘ f = h ∘ g`,
  transport this equation to see that `g (Y f)` is fixed by `h`.
  Uniqueness for **h alone** gives `g (Y f) = Y h` by `FixedType.fusion`.
  Taking `h = f` recovers the deployed two-variable shape.

`FixedType.conservative` proves the last specialization eliminable in the
signed Horn calculus. Equality has no opposite literal there. This proof
does not require order, leastness, a negative predicate, or the
completeness construction. The list of dependencies is an upper bound.

## Connecting to the type language

The same sequent is provably equivalent over the core to a closed
universal statement by `FixedType.solve_iff`. This uses a general
open/close rule for sequents, proved with substitution and projection.
The fixed-point refinement is the equalizer of `f` and `I`. It always
contains `Y f`. The universal statement says that it is a subsingleton
(any two members are equal), equivalently that it is included in the
equalizer of `I` and `K (Y f)`. See `FixedType.subsingleton` and
`FixedType.unique_iff` for the assumptions for each formulation.

For larger groups of signed rules, `Named.compile` accepts a formula for
a named unary predicate. Four one-variable links let provability of each
sign pass back and forth to the formula and its logical negation. The
negative sign requires proof of negation. Failure to find a positive proof
provides no such evidence. The compiler also assumes the standard native
bridges and the two wiring equations. Its input is validity of each
implication in **every** interpretation of the given program theory.
Its output covers forward use and every supported contrapositive in all
extensions. Validity in the completed model alone would be insufficient.

The names above are relative to
`Hstar.Observation.Completion.Reflection.FirstOrder`. Replay with
`lake build Hstar.Oracle.FixedStatement`.
