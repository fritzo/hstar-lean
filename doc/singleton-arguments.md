# Passing a type and its dual as one argument

A [singleton](observer-collections.md) supplies enough information for
dependent function formation. Restricting to singletons still does not
make application a total operation on these representations.

## What one description buys

Write `I` for identity, `BOT` and `TOP` for the least and greatest
programs, `K` for constant functions, `∘` for composition, and `N x` for
the test returning `BOT` exactly below `x` and `TOP` elsewhere.
Given `s = single r`, use three projections.

```
s I BOT      = r
s BOT        = N r
s BOT ∘ K    = N (r BOT)
```

The last line uses the adjunction between forming a constant function
and evaluating at bottom. This gives precisely the missing input to
[dependent product formation](observer-products.md). In particular
there is a **single finite program** taking `single r` to the observer
type of canonical endomorphisms of `r`, for every observer code `r`.
There is no such program on bare codes.

There are two ways to supply descriptions. A [sparse](sparse-duality.md)
principal name fact `p = N r` suffices to build `single r` as
`restrict (J r) p`, where `J` forms joins and `restrict` is the guarded
observer constructor. Alternatively `Spell.singles` uses the admissible
pair binder to take the supremum of `f (single x)` over **all** completed
programs `x`. Thus an upper bound for that one result proves the same
bound for every instance. No new binary relation is required.

## Where the representation stops

If `f` is left adjoint to `g` in information order, then `N (g x) = N x ∘ f`.
This lifts `g` to singleton descriptions. Yet even sending `single f`
to just `N (f TOP)` is impossible in general.

For any `y` below and distinct from `TOP`, take `f = N y`. Then
`N (f TOP) = BOT`. A hypothetical program must also vanish at
`restrict (J BOT) (N (N y))`, which lies below `single f`.
[Double naming](double-name.md) is a program. Passing along an
increasing chain to `TOP` forces vanishing at `single BOT`, where
the required result is `N BOT`. This contradicts the specification.
The argument concerns unrestricted uniform evaluation, leaving room
for more structured classes of substitutions.

## Lean entry points

In `Hstar.Observation.Completion.Dependent.Domain`, see
`supplied`, `Family.typed`, `Code.endos`, `adjoint`, `Spell.singles_at`,
`Spell.sectionsKey_at`, `Spell.endoKey_at`, `no_reverse_eval` and
`no_eval`. Run
`lake build Hstar.Oracle.SingletonBinder Hstar.Oracle.SingletonLimit`.
