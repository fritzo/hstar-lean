# A guard equation for inductive data

One equation on the inputs to the constructors suffices for point
separation and unique decomposition. The constructors may branch.
The decoder need only work on generated inputs, and no equality test
on the final carrier is assumed.

## What gets compared

Let `F D` be the set of possible constructor arguments with recursive
fields drawn from a set `D` of completed programs. A program `f`
builds a value from such an argument. Take `D` to be the **least**
set closed under this operation. A candidate decoder is a program
`k`. Write `I x = x`, `S p q x = p x (q x)`, and `∘` for composition.

Let `E` enumerate `F D`, so that `E p` is the join of `p x` over
those arguments. Put `G q p = E (S p q)`. The test is

```text
G (k ∘ f) = G I
```

For the [regular families](../Hstar/Oracle/GuardedLayers.lean)
below, this holds exactly when `k (f x) = x` for every `x` in `F D`.
It implies that `f` is injective there. On every datum `y`, the
decoded argument `k y` belongs to `F D` and `f (k y) = y`.

## Why the equation works

The proof uses a weaker intermediate form of separation.
A [partial selector](../Hstar/Oracle/ExposedPoints.lean) for `x` returns
identity at `x` and bottom on points outside the principal lower set
of `x`. It can respond on smaller points. Monotonicity bounds their
contribution to a join by the contribution of `x` itself.

Call the subset admitting partial selectors `exposed D`.
A regular family is monotone and satisfies
`F (exposed D) ⊆ exposed (F D)`. This property passes through
[sums, products, composition](../Hstar/Oracle/LayerPolynomial.lean),
the identity family and any fixed selectable set.
The guard equation transports partial selectors forward along `f`.
Consequently `exposed D` is closed under construction. Leastness
makes it the whole carrier. The existing selector theorem then gives
selectors returning bottom at **every** other point, hence exact
order comparison under the guard, and completed zero sets for every
subset. The proof uses neither decidable membership nor uniform
computation of arbitrary subsets.

## Computing the enumeration

A [single fixed point](../Hstar/Oracle/LayerEnumeration.lean) suffices.
Suppose a program `u` takes an enumerator of `X` to one of `F X`.
Write `shift f p = p ∘ f`. The least fixed point of
`e ↦ (u e) ∘ shift f` enumerates the whole carrier. Applying `u`
once more yields the argument enumerator used in the test.

The proof of `enumerate_eq` establishes equality with the specified
join of boxes. The upper bound is by fixed-point leastness. For the
other bound, take all values whose boxes lie below the fixed point
and show that they are closed under construction. No arbitrary callback
is moved through a join in argument position. The [finite programs for
sums and products](../Hstar/Oracle/LayerTerms.lean) provide concrete
transformers.

## Which shapes support arithmetic?

For finite polynomial shapes built from singleton programs, recursive
fields, disjoint sums and products, there is an exact answer.
[Shape.Checks.infinite_iff](../Hstar/Oracle/LayerArithmetic.lean)
says that, subject to the guard equation, the generated carrier is
infinite exactly when both of these syntactic tests pass.

* A **base** can be built without using any recursive field.
* A **recursive field** occurs somewhere in the shape.

Without a base the empty set is closed. Without a recursive field the
layer is finite even when applied to an infinite set. For sufficiency
the [shape compiler](../Hstar/Oracle/LayerShape.lean) constructs three
programs. Write `K x y = x` and `R x a b = b x`.

* `ground` is one closed layer with no recursive input.
* `fill x` builds a layer from one shared argument. At a sum it prefers
  a recursive summand. At a product it passes the same input to both
  children.
* `extract` returns `K` on the ground layer and `R x` on `fill x`.
  At a product it inspects just one field.

Then the [guarded arithmetic](guarded-arithmetic.md) programs are
`z = f ground`, `s = f ∘ fill` and `decoder = extract ∘ k`.
Their iterates lie in the carrier, and local decoding makes them
distinct. For the shape consisting of a leaf or a pair of subtrees the
step builds a node with two identical children.

[Shape.Checks.strength](../Hstar/Oracle/LayerStrength.lean) combines
the proof translation and closed-formula soundness for every infinite
certified shape. Its one guard equation is a criterion for choosing a
presentation in the completion. The finite theory for that presentation
uses the four closed facts described in the arithmetic note.
The compiler uses a sequence **inside** the datatype. In general the
arithmetic quantifiers do not range over all the trees. The separate
`Checks.whole` theorem gives exact order comparison and selectability
on the entire carrier.

## Unique recursion on the entire datatype

The very same guard equation yields a comparison rule for recursion.
Write `H` for the guard on data `D`, as distinct from `G` on arguments
`F D`. Then `H p ≤ H q` means pointwise program order on `D`.
For a program `b` consuming the results of recursive calls, define

```text
step b p x = b (map p (k x))
fold b     = Y (step b)
```

Here [map](../Hstar/Oracle/LayerAction.lean) applies its argument
to every recursive field and preserves labels and tags. The program
`Y` takes the least fixed point. [Checks.sandwich](../Hstar/Oracle/LayerFold.lean)
gives the following Horn rule.

```text
H p ≤ H (step b p)    H (step b q) ≤ H q
----------------------------------------
               H p ≤ H q
```

The proof closes the subset where `p x ≤ q x` under construction.
Thus any solution of the recursion on data agrees with the fold
there. In particular `H (fold f) = H I`. All these statements allow
arbitrary behavior outside the carrier.

[Checks.fusion_on](../Hstar/Oracle/LayerFusion.lean) lets a program
after a fold move inside the fold when the corresponding equation
holds on the intermediate layers. It requires no strictness.
For example, let another constructor `g` have a checked decoder
for the same shape. Folding with `g` converts from the first
representation to the second. Folding with `f` using the second
decoder converts back. [Checks.convert_back and Checks.equiv_at](../Hstar/Oracle/LayerIsomorphism.lean)
prove the round trip and exhibit an isomorphism implemented in both
directions by finite terms. These are sound additional rules for
the completion, separate from the proof translation.

## Induction without a logical connective

A single comparison tests closure of a zero set under all constructors.
Let `BOT` denote the least program and `DIV` take it to itself and
every other input to the greatest program. Write `scan` for the
enumerator of the data. The [gather](../Hstar/Oracle/LayerChildren.lean)
program joins just the recursive fields, using `BOT` for an empty join.
Let `children p = step gather p`. For example, at a binary node with
children `x` and `y`, the result is `p x ⊔ p y`, where `⊔` means join.

For any certified presentation the following are equivalent.

```text
H p ≤ H (DIV ∘ children p)
H p ≤ H (children p)
scan p = BOT
```

The first line says that whenever the test vanishes on the children
it vanishes at the parent. In particular it has to vanish at every
leaf. `Checks.closed` identifies this premise with closure of the
zero set. `Checks.induction` gives the conclusion on the **whole**
datatype. Conversely if the test vanishes everywhere on data, even
the second, unmasked comparison holds.

The equivalence extends to any `step b` in place of `children` if
`scan (step b BOT) = BOT`. In [Checks.strict_iff](../Hstar/Oracle/LayerInduction.lean)
take the upper solution in the comparison rule to be `BOT`.
For `Checks.hereditary` absorb `DIV` into `b`. No hypothesis about
the behavior of `b` on non-data is used.

## What if a constructor forgets its inputs?

One guard per shape suffices for induction on the output of **any**
constructor, including one with no decoder. Take the identity as both
constructor and decoder for the source. These data are the ordinary
finite trees of that shape. Use subscript `0` for operations on those
trees. Given any program `b`, let `u = fold0 b` and let `scanB`
enumerate the data generated by `b`.

[Checks.image and Checks.scan_fold](../Hstar/Oracle/LayerImage.lean)
prove that the image of the trees under `u` is exactly the generated
carrier and, for every callback `p`,

```text
scanB p = scan0 (p ∘ u).
```

Every layer with recursive fields in the image comes from a layer
of trees. This is where it matters that the two fields of a product
can choose *independent* preimages. Closing the image under construction
proves surjectivity. Duplicated results do not affect the join.

Thus the preceding induction rule on trees, with `p ∘ u` for the test,
gives induction on the outputs (`by_trees`). For two callbacks `p,q`,
`H0 (p ∘ u) ≤ H0 (q ∘ u)` checks pointwise order on all outputs.
Even the original decoding certificate for a finite constructor
`b` and candidate decoder `k` can use that same source guard
(`check_by_trees`).

```text
H0 (k ∘ u) = H0 (map u)
```

The left side decodes the folded tree. The right side folds only its
children. This check is required for the earlier arithmetic construction.
Surjectivity by itself implies neither selectability nor infinitude.

## A shorter rule and a counterexample

If the outputs are selectable, the guard `G` on constructor arguments
already works. Injectivity is unnecessary. [input_order](../Hstar/Oracle/LayerCases.lean)
gives the following equivalence for constructor `f`.

```text
G (p ∘ f) ≤ G (gather ∘ map p)    iff    scan p = BOT
```

In [Collapse.counterexample](../Hstar/Oracle/LayerCollapse.lean)
the shape has one leaf and one unary constructor. The leaf returns
`BOT` and every successor returns `TOP`, the greatest program.
For `p = I` the step at `BOT` ought to fail. But the argument with
child `TOP` dominates the one with child `BOT`, and its child result
is already `TOP`. Under the join, even an arbitrary monotone callback
cannot expose the failure. The displayed comparison holds and the
conclusion is false. Use the tree rule when separation is unknown.

## Checking the results

The Lean names above are relative to
`Hstar.Observation.Completion.Generation.Layer.Shape`. The following
commands check the statements, their axiom dependencies and imports.

```sh
lake build Hstar.Oracle.LayerStrength Hstar.Oracle.LayerImage Hstar.Oracle.LayerCollapse
lake env leanchecker Hstar.Oracle.LayerStrength Hstar.Oracle.LayerImage Hstar.Oracle.LayerCollapse
lake test
```
