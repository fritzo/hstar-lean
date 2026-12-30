# Classifying switch equations by three paths

Within an infinite grammar of possible comprehension certificates,
the [single switch equation](switch-equation.md) uses the fewest
switch calls. There are 24 minimal choices. The classification concerns
isolation and [boxed comprehension](diagonal-equations.md). The direct
order test for membership in the arithmetic theory uses an additional
linearity argument.

## The search space

Choose a finite binary tree of any depth. For inputs `x,y`, an
observation `f`, and a proposed switch `m`, allow four kinds of leaves
and four labels for every internal node.

```text
leaf      f x, f y, BOT, TOP
node      m u v left right        with u and v independently x or y
law       tree = f y              for all x,y in the carrier and all f
```

Here `BOT` and `TOP` denote the least and greatest programs.
Every node uses the same `m`. A correct Boolean switch chooses the
left child on equal inputs and the right child on distinct inputs.
A law **fits** if such switches satisfy it on nontrivial carriers.
A law is **safe** if whenever *any* completed program satisfies it,
every subset of the carrier is representable by an upper bound on
boxed points.

## The answer

[Tree.criterion](../Hstar/Oracle/ChoicesMinimal.lean) gives an exact
test for both properties together.

| Path | Required terminal |
| --- | --- |
| Always left | `f x` |
| Left for identical labels and right otherwise | `f y` |
| Always right | Anything except `f y` |

[Tree.fits_iff](../Hstar/Oracle/ChoicesBoolean.lean) checks the
Boolean reading. It requires the first path to end at either observation
and the second at `f y`. For any fitting tree, [Tree.exact](../Hstar/Oracle/ChoicesExact.lean)
proves safety exactly when neither constant direction ends at `f y`.
A failure provides one of two explicit finite switches on the carrier
containing just `BOT` and `TOP`. Always taking the offending direction
satisfies the equation on every carrier, even this comparable pair.

[Tree.minimal_iff](../Hstar/Oracle/ChoicesMinimal.lean) classifies
the shapes with at most two calls. To reach all required leaves,
the path for distinct inputs takes one left and one right turn in
either order. Each call then has two possible labels. The unused
leaf has three choices. This gives `2 × 2 × 2 × 3 = 24`.
`Tree.example_iff` identifies the equation used in the arithmetic
proof by definitional equality.

## Why the test suffices

Replace every observation of the first point by `TOP` and every
observation of the second by `BOT`. [Tree.probe_at](../Hstar/Oracle/ChoicesCode.lean)
compiles this substitution to a finite program taking the switch
and both points as arguments.

At equal points each node uses the same binary program. Feeding the
whole tree constant observations first forces this program to return
the corresponding extremes on the two constant input pairs. The
[corner argument](../Hstar/Oracle/ChoicesCorners.lean) then shows
that at least one of the two mixed pairs returns `TOP`. If the left
argument alone suffices, the always-left path propagates `TOP`.
Otherwise the program acts as right projection on the extremes,
and the diagonal equations exclude constant leaves at the end of the
always-right path.

Thus the probe returns `TOP` on every equal pair. Where the first point
is not below the second, an observation achieving exactly those leaf
values makes the equation force `BOT`. Monotonicity excludes strictly
comparable points. [Tree.Law.exact](../Hstar/Oracle/ChoicesProbe.lean)
therefore gives a uniform test of distinctness on the carrier.

```sh
lake build Hstar.Oracle.ChoicesMinimal Hstar.Oracle.ChoicesBoolean
lake env leanchecker Hstar.Oracle.ChoicesMinimal Hstar.Oracle.ChoicesExact
```
