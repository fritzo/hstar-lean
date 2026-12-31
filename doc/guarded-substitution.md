# Three-valued tests and Scott closures share an algebra of substitution

One finite Scott closure `G` classifies all the partial generators in
[generated domains](generated-domains.md). Its extensive idempotent
members are exactly the [observer types](observer-universe.md). Keeping
the other idempotents lets a context contain exactly the two Boolean
selectors. Observer types alone cannot do this.

## Read the constants first

A substitution can ignore a row, read one value, or reject the row.
Work in the completed program order. Write `BOT` and `TOP` for the
extremes, `I` for identity, `K a` for the constant function with value
`a`, `B` for composition (also written `∘`), and `S g h x = g x (h x)`.
The Scott closure `SEMI` rounds up to the three values `BOT, I, TOP`.
For a transformer `r` of open programs define

```
status r x a = r (K a) x
```

Call `r` guarded when it satisfies two tests.

* `status r ≤ B ∘ status r`. By the [composition test](composition-test.md)
  this requires each status to be one of the three values.
* `r (S g h) = S (r g) (r h)` for all programs `g,h`.

Since `g = S (K g) I`, these conditions force
`r g x = status r x (g (r I x))`. Conversely **any** test `p` and
decoder `c` give such a transformer by `r g x = p x (g (c x))`.
Composition stays in the class and
`status (r ∘ t) = r (status t)`. Taking `r = S p` recovers ordinary tests.

## A least approximation with a finite program

The [evaluation adjoint](evaluation-adjoint.md) supplies the decoder.
Write `extract` for that program, `V` for Scott closure generation, and
`U` for the observer classifier. Then

```
G f g x = SEMI (status f x) (g (extract (fun h => f h x)))
V G = G
V ∘ G ∘ V = U
status (G (S p)) = SEMI ∘ p
```

At status rounded to `BOT`, even the constant `TOP` argument yields
bottom, so the whole row is empty. At `I`, the adjunction bounds the
row by evaluation at the extracted argument. At `TOP` the bound is
automatic. This proves `f ≤ G f`. On guarded rows extraction recovers
the argument exactly when it matters. Thus `G` returns the least
guarded substitution above its input. It fixes `BOT` and retains the
difference between failure and error. On extensive inputs it agrees
with the earlier [lax substitution closure](partial-substitution.md).

## Dependent contexts and an example

Take any guarded `r` with `r ∘ r = r`. A value `x` is admitted when
`r f x = f x` for all `f`. Then `r f ≤ r g` is exactly comparison on
admitted values. The generated values serve as their own indices.

* For any idempotent cast `c` and test `p`, the transformer taking
  `f` to `S p f ∘ c` admits exactly `c x = x` and `p x = I`.
  With the disambiguating Boolean cast and `p x = SEMI (x I I)` this
  gives exactly `K` and `K I`. An observer containing both also
  contains `BOT`. Cases with values `a,b` use `fun z => z a b`, even
  for a dependent motive.
* Given such contexts `t x` at admitted values of `r`, the finite
  construction `extend r t` admits exactly Church pairs of a valid
  `x` and a valid `y` in `t x`. Decode the first projection before
  selecting the second context. A single comparison on the extension
  then checks a dependent inequality.

Theorems live in `Hstar.Observation.Completion.Dependent.Domain`.
See `guarded_iff`, `guarded_code`, `guards_fixed`, `guard_closure`,
`guards_sandwich`, `Extension.extension`, `Extension.compare`,
`Two.boolean`, `Two.separate` and `Two.eliminate`. The finite terms
are checked in `Spell.guards_value`, `Spell.bit_value`, and
`Spell.extend_value`. These are completed-model results. The test for
idempotence remains an additional equation. Closure of these contexts
under arbitrary dependent function types has not been shown.
