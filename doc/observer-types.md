# A type is a closure on observations

One program `R` determines a domain, its equality on functions, its order
on functions, and the operation choosing a canonical representative.
[ObserverType](../Hstar/Oracle/ObserverType.lean) proves the key law.

```
f ≤ R g     iff     ∀ x in the domain, f x ≤ g x
```

Thus `R g` is the **greatest** program agreeing with `g` on the domain.
In particular `R f = R g` decides agreement as an equation, with no
claim of a decision algorithm. Write `≤` for information order, `BOT`
and `TOP` for its extremes, `⊔` for join, `I` for identity, `K x` for
the constant function returning `x`, `B` or infix `∘` for composition,
`C` for argument exchange, and `J` for the join combinator.

## Three conditions on a code

Write `V` for Scott closure and `DIV` for the detector that fixes `BOT`
and sends every other input to `TOP`. A code satisfies three equations.

```
V R = R
DIV ∘ (R BOT) = R BOT
R = J (R BOT) ∘ C B (R I)
```

Reading the third equation pointwise gives
`R f x = R BOT x ⊔ f (R I x)`. A member `x` has
`R BOT x = BOT` and `R I x = x`. Equivalently the evaluator `C I x`
absorbs the closure, so membership costs one inequality
`(C I x) ∘ R ≤ C I x`. If `R BOT x = BOT`, the projection `R I x`
is a member. Otherwise all observations return `TOP` at `x`.
This proves the key law by monotonicity.

* Codes are extensional. `R ≤ T` precisely when every member of `T`
  belongs to `R`. This order reversal agrees with the usual order on
  Scott closures.
* `I` codes all programs. `TOP` codes the empty domain. Every nonempty
  code has a least member `R I BOT`. Unlike a raw closure, a code can
  exclude the greatest element.
* For codes `R,T`, a program `f` maps the first domain to the second
  exactly when `R ∘ (C B f) ∘ T ≤ R ∘ (C B f)`.
  This transports a comparison between observers to a typing judgment.

See [ObserverMembership](../Hstar/Oracle/ObserverMembership.lean).

## Constructing and intersecting domains

Given a closure `c` and any two-valued failure test `p`, the program
`J (p ∘ c) ∘ C B c` codes exactly the fixed points of `c` on which
`p` vanishes. The short form `J p ∘ C B c` works if `p ∘ c ≤ p`.
[ObserverGuard](../Hstar/Oracle/ObserverGuard.lean) includes the case
`p = N u` when the greatest allowed argument `u` is fixed by `c`.
Here `N` is [annihilation](sparse-duality.md).

Ordinary type intersection `P R T = V (R ⊔ T)` is again a code and
its members are exactly the common members. The proof uses the
alternative formula `V (R ∘ T)` for closures. In particular it avoids
distributing arbitrary functions over joins. The central iteration
identity, for `I ≤ c`, is

```
V (J p ∘ C B c) = J (p ∘ V c) ∘ C B (V c).
```

[ObserverOrbit](../Hstar/Oracle/ObserverOrbit.lean) proves the identity
by showing that `f ∘ c ≤ f` and `x ≤ c x` imply `f (V c x) = f x`.
[ObserverIntersection](../Hstar/Oracle/ObserverIntersection.lean)
applies it to alternating projections.

## Recovering a largest member

[ObserverBound](../Hstar/Oracle/ObserverBound.lean) proves a precise
interface. The largest member is `u` exactly when `Names u (R BOT)`
holds, meaning `R BOT = N u`. There is no uniform program computing this
member even on codes known to have one. A larger code can have a smaller
largest member. Given a proposed member, the principal test equations
certify this external parameter without a binary table.

Run `lake build Hstar.Oracle.ObserverIntersection Hstar.Oracle.ObserverBound`.
