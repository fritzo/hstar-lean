# The full powerset from two program equations

Two finite programs `E` and `U` suffice. For **arbitrary** completed
programs `p` and `q`, the following two equations hold exactly when
they name a unique subset of the natural numbers and its complement.

```text
p ⊔ q = U              p ∘ q = E
```

Here `⊔` is nondeterministic join, `∘` is composition and `≤` is
observation order. On these names **union is join, intersection is
composition and inclusion is order**. This is the Boolean center of
the interval from `E` to `U`, meaning the elements with complements
in that interval. No separate type assertion is needed. The
[exact theorem](../Hstar/Oracle/MaskBoolean.lean) quantifies over
all arguments, including those with no finite representative.

## The endpoints

Both endpoints use the usual least closure `V f x`, the least `y`
above `x` satisfying `f y ≤ y`. Write `I x = x`, `K x y = x`,
`B f g x = f (g x)` and `C f x y = f y x`. Juxtaposition denotes
application. Let `BOT` be the least behavior. Take `L` and `R` from
[linear pairing](mask-streams.md). All displayed operations are
finite terms over the original combinators.

```text
L p f x y = p (f x BOT)          R p f x y = p (f BOT y)
z = L I                          U = V R z

D = C B ⊔ B                      M = B ∘ D
T = B (C B M) ∘ C B R            E = V T B z (D BOT)
```

Let `a n = R^n z` be the program selecting slot `n`, with exponent
denoting iteration. The name of a set is the join of `E` and all
its selected slots. Membership of `n` in the set named by `p` is
just `a n ≤ p`.

## Why the bottom is different

Two nonzero programs below identity always have nonzero composite.
Both preserve the greatest behavior. Taking `BOT` as the empty set
would therefore fail even on two disjoint singletons. We need to
identify exactly the information left over when no coordinate is
selected.

For each slot `n`, define its missing-coordinate bound `g n` by
starting at `D BOT` and iterating `M` exactly `n` times. A program
`p ≤ I` sees `n` if it is **not** below `g n`. In the model
[miss_iff](../Hstar/Oracle/MaskGap.lean) gives a way to compute such
bounds. A bound `b ≤ I` is prime if `p ∘ q ≤ b` implies
`p ≤ b` or `q ≤ b` for programs below identity. Then

```text
p I ≤ b    iff    p ≤ D b.
```

To see this, decompose `p` into finite projections. A piece of the
form `f ↦ v ∘ f ∘ u` gives `v ∘ u` at identity. Primality bounds
one of the two projections by `b`, exactly the two alternatives in
`D b`. The operations `D` and `B` both preserve prime bounds.
The [coordinate calculation](../Hstar/Oracle/MaskResidual.lean) gives
`a i ≤ g n` exactly when `i` differs from `n`.

Now `T f x y = f (R x) (M y)`. Applying its closure to the composition
combinator `B` and the two seeds computes the join of `a n ∘ g n`
over all `n`. This is precisely `E`.

## Why the equations have no unintended solutions

The join of the slots is `U ≤ I`. Within this interval composition
is meet and distributes over arbitrary joins. Thus a program `p ≤ U`
is the join of its fragments `a n ∘ p`. Whenever `p ≤ g n`, that
fragment is below `E`. It follows that `p` is below the name of
a set exactly when every slot it sees belongs to that set.

Primality makes the visible slots of a composite the intersection.
The visible slots of a join are the union. This proves the set operations
on names. In any solution of the two equations each component lies
below the name of its visible slots, and those two names are complements.
Distributing the intersection of either name with `p ⊔ q` shows that
it must coincide with its corresponding component.

## Scope and review

This is a semantic representation and a source of short algebraic
identities. It supplies no program computing complements. Complement
reverses order and every program is monotone. A separate
[proof translation](center-arithmetic.md) using singleton names supplies the
proof-theoretic lower bound.

Names in `Hstar.Observation.Completion.MaskStream` include
[region_iff, region_order, region_meet, region_join](../Hstar/Oracle/MaskInterval.lean),
[center, atom_mem](../Hstar/Oracle/MaskCenter.lean) and
[floor_exact, complement_exact](../Hstar/Oracle/MaskBoolean.lean).

```sh
lake build Hstar.Oracle.MaskBoolean
lake env leanchecker Hstar.Oracle.MaskInterval Hstar.Oracle.MaskCenter Hstar.Oracle.MaskBoolean
```
