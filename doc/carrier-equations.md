# A carrier from any two programs

Choose arbitrary programs `P,w`. Two equations in the prospective
member `x` define a carrier on which every subset has a name by
ordinary order. Neither parameter needs a validity proof. Moreover
the syntax of the reflection calculus proves that one such carrier
contains all Scott data, using no comprehension.

## The two equations

Let `C x f = f x` and `BOT` be the least program. Write
`h,t` for the projections of a pair and use the following programs
from the [switch construction](switch-equation.md).

```text
m x y      = x (h (w y)) (t (w y))
u x y f    = m x y (f x) (m x x (f y) BOT)
```

[Flat.Domain.guard](../Hstar/Oracle/FreeGuardPrinciple.lean) says
that both equations below hold.

```text
(λf. P f x) = C x
P (u x)     = P C
```

If `x,y` are members, apply the second equation for `x` to `y`
and use the first equation for `y` on both sides. This gives
`u x y = C y`, exactly the switch law. No monotonicity of a logical
operator, enumeration or idempotence of `P` is needed.
[Flat.Domain.direct](../Hstar/Oracle/FreeGuardModel.lean) obtains
membership by order from these conditions.

## Why this retains arithmetic

With `P` the Scott [callback stream](loop-streams.md), the first
equation is precisely the data guard. The uniform switch proof gives
`u x y = C y` on all pairs of data. Use data membership as the
invariant while keeping `x` as an external parameter.
[Callback.on_points](../Hstar/Oracle/FreeGuardCompare.lean) gives
the second equation. [Rules.collect_smaller](../Hstar/Oracle/FreeGuardMono.lean)
checks that collection on a larger guard implies collection on any
formed subguard. Thus the guard construction can replace a separate
certificate premise in the proof translation.

The [enumeration construction](certified-domains.md) also accepts
two arbitrary parameters. It obtains a comparison returning identity
on the diagonal, while this one directly supports ordinary order as
membership. The two constructions ask different things of the
programs that witness a particular carrier.

```sh
lake build Hstar.Oracle.FreeGuardModel
lake env leanchecker Hstar.Oracle.FreeGuardPrinciple Hstar.Oracle.FreeGuardModel
```
