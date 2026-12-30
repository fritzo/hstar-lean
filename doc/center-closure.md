# Recognizing sets without complement witnesses

A finite program `F` recognizes the entire [Boolean center](boolean-center.md)
by one order guard and one equation. All quantifiers in the equivalence
range over completed programs. Write `I` for identity, `E,U` for the
lower and upper endpoints of the center, `V` for least closure, `Y`
for least fixed point, `⊔` for join, `∘` for composition and `≤` for
observation order. The following four conditions on `p` are equivalent.

* There is a `q` with `p ⊔ q = U` and `p ∘ q = E`.
* `p ≤ I` and `F p = p`.
* `p ≤ U` and `F p ≤ p`.
* `p ≤ U` and `V F p = p`.

The first line already characterizes the full external powerset of the
natural numbers within this interval. The three new tests let a rule
use one program variable, leaving the other available for a function
or a second set. This result recognizes arbitrary completed names.
It does not construct a uniform complement or give finite names to
all external subsets.

## The construction

Read slot zero by applying the program to identity. On inputs below
identity the result stays below identity. The existing `check` sends
its least element `BOT` to itself and every other such value to
identity. This specific choice of detector matters because the slots
are deflations, meaning programs below identity.

In [WorkCenterRead](../Hstar/Oracle/WorkCenterRead.lean), `bit`
performs that test. The `advance` operator applies the slot reader
to the tail and shifts the result to the right. Close it starting from
the reader at slot zero to obtain `decode`. Join the result pointwise
with the constant returning `E` to obtain `canonicalize`, written
`F` here. The earlier `project` reads the left projection at each step.
This construction instead tests visibility against the prime missing-slot
bound, precisely what is needed to respect the lower endpoint.

Theorem `Center.exact` proves that on every deflation `p`, the result
is the region of slots whose missing-slot bounds do not dominate `p`.
In particular `F` preserves both joins and composition on deflations.
Theorem `Center.full` proves `V F p = p ⊔ F p` there. Extensivity of
`F` itself is used only below `U`. See `recognizes`, `intro_iff`
and `short` in [WorkCenterClosure](../Hstar/Oracle/WorkCenterClosure.lean).

## Native rules

[WorkCenterRules](../Hstar/Oracle/WorkCenterRules.lean) groups the rules
below. Each comma on the right separates independent conclusions.

```text
endpoints
  F BOT = E, F I = U, Y F = E, E ≤ U, U ≤ I, F E = E, F U = U

normalize
  p ≤ I                  ⇒ F p ≤ U, F (F p) = F p, F (p ∘ U) = F p
  p ≤ U                  ⇒ p ≤ F p, V F p = F p
  p ≤ I, q ≤ I           ⇒ F (p ⊔ q) = F p ⊔ F q, F (p ∘ q) = F p ∘ F q

complements
  p ⊔ q = U, p ∘ q ≤ E   ⇒ F p = E ⊔ p
  p ⊔ q = U, p ∘ q = E   ⇒ F p = p
  p ≤ U, q ≤ U           ⇒ (p ∘ q ≤ E  ↔  F p ∘ F q = E)
  p ≤ U, F q = q, F p ≰ q  ⇒ p ≰ q
```

The first complement rule allows overlap below `E`. Joining both inputs
with `E` gives exact complements, as proved in `Center.relax`.

[WorkCenterHead](../Hstar/Oracle/WorkCenterHead.lean) supplies `access`.
Let `a` denote the first slot program `MaskStream.zero` and `t` the
tail reader `MaskStream.readR`. With the common guard `p ≤ I` it gives

    p I ≰ BOT   ↔   a ≤ F p
    p I ≤ BOT   ↔   a ≰ F p
    t p ≤ I
    F (t p) = E ⊔ t (F p)

Each double arrow stands for two forward rules. These observations work
on inputs that have yet to be recognized as set names. The negative
premises require explicit failed comparisons.

```sh
lake build Hstar.Oracle.WorkCenterHead
lake env leanchecker Hstar.Oracle.WorkCenterRead Hstar.Oracle.WorkCenterClosure
```
