# Recursion on a family of programs

Least fixed points can be computed one input at a time. Uniqueness
of the whole recursive function can hold even when a particular
input has multiple solutions. Both facts apply to finite terms in the
completed model.

## A domain presented by two programs

Take a [source](generated-domains.md) with gate `p` and decoder `a`.
Its domain consists of outputs `a i` for indices `i` with `p i = I`.
Here `I` is identity, `B` composition, `C` exchanges arguments and
`S p f i = p i (f i)`. Use `∘` for composition, `≤` for observation
order and `BOT` for the least program.

Call a source split if each output is also a valid index representing
itself. Pure tests and all idempotent decoders with an always-true
gate qualify. Two native conditions characterize this presentation.

```
p ≤ B ∘ p             the gate is a three-valued test
R ∘ R = R             the source is split, where R = S p ∘ C B a
```

The [composition criterion](composition-test.md) handles the gate.
The program `R` restricts functions to the domain. On an admitted
index it returns the answer at the decoded input. On other indices
it forgets the function. Applying idempotence to the constant identity
function and the identity function recovers the two requirements of a
split source.

## Lifting an entire algebra

A program `b` assigns an operator `b x` to each input `x`. Define
`F b = R ∘ S b`. On members `x` of a split source this means
`F b f x = b x (f x)`. Globally the following hold as program facts,
including on arguments outside the domain.

* `F b ≤ F c` exactly when `b x ≤ c x` at every member.
* `F` preserves join and takes pointwise composition to composition.
  The constant family of identities maps to `R`, which acts as identity
  on these operators from both sides.
* `F b` is idempotent exactly when every `b x` is idempotent on the
  admitted indices.
* For least fixed point `Y` and Scott closure `V`,
  `Y (F b) = R (Y ∘ b)` and `V (F b) ∘ R = F (V ∘ b)`.
  The restriction on the input of the closure keeps the initial value
  within the represented functions.

Each equation concerns a single shared input. No arbitrary program
is assumed to preserve joins.

## A limit on replacing quantifiers with uniqueness

If every `b x` has a unique fixed point, then `F b` has a unique fixed
point. In fact it suffices that the local condition hold on any subset
dense for comparison of programs. That means comparisons on this
subset imply comparisons everywhere on the domain.

Here is a counterexample to the converse. Represent a sequence of
programs by the projection retaining its rows at a separated sequence
of data. These are the parameters `x`. Form a graph with potential
edges from each natural number `i` to its successor. The row at
`i` of `x` controls that edge. The operator `b x` evaluates the
existing graph recursion with those gates.

* Parameters zero from some index onward give well-founded graphs.
  Hence all those operators have unique fixed points. This uses the
  seeded recursion result, which works even if a gate is non-strict.
* Such parameters are dense. Cut the input at successively larger
  indices using the equality probes and restrict back to the data.
  The increasing sequence has the original parameter as its supremum.
  Continuity transfers all comparisons. Therefore `F b` has a unique
  fixed point.
* At the parameter with identity on every row, every successor edge
  is enabled. The graph has an infinite path, and the gates are
  strict. The criterion `DataPrograms.rows_iff` gives nonuniqueness.

`Infinite.finite` supplies finite syntax for the decoder, family and
exceptional input. The theorem concerns solutions in the completion.
It does not require the competing solutions to have finite syntax.

There is a positive converse at any member whose principal upper set
has a program returning identity on that set and zero elsewhere within
the domain. This includes a member with an equality selector. At such
a member a local postfixed point (a value bounded above by its image)
extends to a global postfixed point by using the indicator to erase it
outside the upper set. Uniqueness globally therefore implies uniqueness
in that fiber. This is a sufficient condition.

## Review

The names are relative to `Hstar.Observation.Completion.Dependent`.
Start with `Source.split_iff`, `Source.act_le`, `Source.Split.comp`,
`Source.Split.loop`, `Source.Split.closure`, `Source.Split.dense_unique`,
`Infinite.finite` and `Source.Split.exact_unique`.

```sh
lake build Hstar.Oracle.SectionTerms Hstar.Oracle.SectionWitness
lake env leanchecker Hstar.Oracle.SplitSource Hstar.Oracle.FiberAction Hstar.Oracle.FiberRecursion Hstar.Oracle.DenseSections Hstar.Oracle.SectionLimit Hstar.Oracle.SectionTerms Hstar.Oracle.SectionWitness
```
