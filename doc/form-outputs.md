# Formation gives program equations

A formed predicate returns a pair at every input or a constant
function at every input. A **single strictness test** distinguishes
these cases. [Outer.uniform](../Hstar/Oracle/WorkOuter.lean) proves
this for arbitrary completed inputs, with no restriction to data.
Here a pair of values `a,b` sends a callback `f` to `f a b`.

## Why the outer constructor stays fixed

Compare the output at the least input `BOT` with any other output.
A pair takes `BOT` and the greatest program `TOP` to themselves.
A constant function that bounds a pair above must therefore be
`TOP`. A constant bounded above by a pair must be `BOT`.
The decoding rules exclude both extremes. This is why the two
outer shapes cannot mix. Atoms and rejections may both be treated
as constants in this argument.

## Three independent blocks

[WorkOuterRules](../Hstar/Oracle/WorkOuterRules.lean) uses only the
[signed predicates and program operations](signed-extension.md).
Use `x[y]` for composition, `K a` for the constant returning `a`,
`Y` for least fixed point and `C f x y = f y x`. Define
`pack p = h[p] & t[p]` by pointwise pairing of the two projections
and write `DIV` for the nonzero detector. An initial N marks the
negative of a predicate.

The block `outer` has one variable per rule. It distinguishes
pairing from constant outputs, even for a proposition whose truth is
unknown. The fixed point of a pair is least at `BOT`, and that of
a constant is its value.

    Form p                       ⇒ NClosure p
    Form p                       ⇒ TOP ≰ p TOP
    Form p                       ⇒ Y[p] = C p BOT
    Form p                       ⇒ Form (K (Y p))
    Form p, Strict (p BOT)       ⇒ pack p = p
    Form p, NStrict (p BOT)      ⇒ K[Y[p]] = p
    Valid p, Strict (p BOT)      ⇒ Proof p

In the last row both sides of the pair are always true, which suffices
for implication. A proof need not itself be valid. The reconstruction
step requires well-formedness. Unrestricted reconstruction of a pair
from its projections would be unsound.

The block `exports` uses only one proof fact per rule. It produces
an equation or a native order or strictness fact, with no extra
logical inputs.

    Proof p    ⇒ pack p = p
    Proof p    ⇒ p ≤ K DIV
    Proof p    ⇒ Y[p] = BOT
    Proof p    ⇒ Strict (Y p)
    Proof p    ⇒ Strict (p BOT)

The block `outputs` can touch many existing applications. A pair
has two distinct fixed points while a constant has exactly one.
[Outer.unique](../Hstar/Oracle/WorkOuterTest.lean) therefore connects
strictness with [uniqueness](unique-rules.md) on all outputs.

    Proof p                      ⇒ Strict (p x)
    Form p, Strict (p x)         ⇒ NUnique (p x)
    Form p, NStrict (p x)        ⇒ Unique (p x)
    Form p, Unique (p x)         ⇒ NStrict (p BOT)
    Form p, NUnique (p x)        ⇒ Strict (p BOT)

Start with `exports` alone. A useful control with neither formation nor
uniqueness tables is to add just the first row of `outputs`. Track the
cost of scanning applications of proof keys against the strictness
facts that lead to merges or failed comparisons elsewhere.

```sh
lake build Hstar.Oracle.WorkOuterRules
lake env leanchecker Hstar.Oracle.WorkOuter Hstar.Oracle.WorkOuterTest Hstar.Oracle.WorkOuterRules
```
