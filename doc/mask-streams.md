# A powerset below identity

The fixed points of one finite program below a finite bound correspond
in both directions of order to **all** subsets of the natural numbers
in the completion. Membership is also an order comparison. The bound
is an ordinary Scott closure, so induction for inclusion is already
a closure rule. [MaskStream.presentation](../Hstar/Oracle/MaskPower.lean)
states the bijection as a domain test.
A [second representation](boolean-center.md) makes intersection
ordinary composition and characterizes complementary sets by two equations.

## Linear pairing

The same four programs work for pairs and for streams. Write
`I x = x`, `K x y = x`, `W f x = f x x`. Juxtaposition is application,
`≤` observation order, `BOT` the least behavior, `⊔` join and
`∘` composition. A deflation here is a program `p ≤ I`. Each is
strict, meaning `p BOT = BOT`. Use these
[finite combinators](../Hstar/Oracle/MaskStream.lean).

```text
L p f x y = p (f x BOT)          h p = W (p K)
R p f x y = p (f BOT y)          t p = W (p (K I))
```

Each maps deflations to deflations. They preserve arbitrary joins.
On this type `h (L p) = p` and `t (R p) = p`. The two cross
applications give `BOT` by strictness. Thus `L p ⊔ R q` is a pair of
deflations in the very same type.

## Streams and their order

Pack a sequence by joining all placements. For natural index `n`
put `place n p = R^n (L p)` and `view n p = h (t^n p)`, where the
exponent denotes iteration. Each coordinate reads back exactly,
and [pack_order](../Hstar/Oracle/MaskProduct.lean) reflects pointwise
order. Even though an arbitrary sequence need not have a finite name,
mapping a finite program `f` over the coordinates and repacking them
uses the [finite expression](../Hstar/Oracle/MaskTabulate.lean)

```text
tabulate f = V (λr. R ∘ r ∘ t) (L ∘ f ∘ h).
```

This is an equality to the specified infinite join. Here `λ` denotes
function abstraction and `V a x` the least `y` above `x` with
`a y ≤ y`. The term uses combinators alone.

## Sets and induction

Name a set by packing its membership bits. The
[nonzero test below identity](deflation-axes.md) called `check`
returns `I` on every nonzero deflation and `BOT` at `BOT`. These
serve as the bits for present and absent. Put

```text
P = tabulate check       z = L I       U = V R z
```

The equation `P x = x` together with `x ≤ U` recognizes the names
exactly. The latter bound can equivalently be replaced by `x ≤ I`.
The bound matters because the Boolean test only has the stated
behavior on deflations. `R^n z ≤ x` is membership of index `n` in
a named set `x`. The universal set is exactly `U`. In particular

```text
z ≤ x,  R x ≤ x   =>   U ≤ x.
```

This is the native leastness rule for `V`. The result gives another
model of sets and their induction principle. A proof translation to
these terms remains open. The arbitrary joins in the model do not
supply a finite comprehension program.

## Checking the construction

Names are relative to `Hstar.Observation.Completion.MaskStream`.
The main statements are `view_pack`, `pack_order`, `tabulate_at`,
`induction`, `presentation`, `name_order` and `member`.

```sh
lake build Hstar.Oracle.MaskPower
lake env leanchecker Hstar.Oracle.MaskProduct Hstar.Oracle.MaskTabulate Hstar.Oracle.MaskPower
```
