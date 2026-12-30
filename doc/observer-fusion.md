# Moving an observation across recursion

The following equation has neither a strictness premise nor a uniqueness
premise. Here `Y` is least fixed point, `∘` is composition, and
`f,g,r` are arbitrary completed programs.

    (r ∘ g) ∘ r = r ∘ f   ⇒   Y (r ∘ g) = r (Y f)

Both inequalities work separately in the same direction. For the
direction bounding the right side, the initial observation of the least
program is below the left side because the latter already factors
through `r`. Induct on finite iterates. In the other direction apply
leastness. See [WorkFusion](../Hstar/Oracle/WorkFusion.lean).

## Two-variable versions

Use `S f g x = f x (g x)`, `B f g = f ∘ g`, `K a` for
the constant at `a`, `I` for identity and `V` for least closure.
`Fusion.transport` takes `g = f` above and supplies the equation
and both inequalities as independent rules. It also supplies
`Y (S f) = Y ∘ f`.

A pointwise restriction `r` compares functions precisely at the inputs
where its output agrees with every input function. The following laws
hold for each such restriction.

    r ∘ r = r
    (r ∘ S f) ∘ r = r ∘ S f
    (r ∘ B f) ∘ r = r ∘ B f
    Y (r ∘ S f) = r (Y ∘ f)

[WorkFusionKeys](../Hstar/Oracle/WorkFusionKeys.lean) supplies the four
unconditional laws in `Fusion.usingScope Fusion.mask` with one variable
for the mask parameter. `Fusion.callbacks` uses the fixed
[callback](loop-streams.md) from the data guard and adds the two direct
application forms of the middle equations. In particular the last
law needs just one variable in the callback case.

## A zero test as a closure

Let `DIV` send the least program `BOT` to itself and every other
value to the greatest. Let `J` be binary join, also written `⊔`.
Define the constant `M = J ∘ (B DIV)`. The four restriction laws
apply to `r = M f`. [WorkMaskRules](../Hstar/Oracle/WorkMaskRules.lean)
also certifies the following bundles. Double arrows are pairs of rules.
See [working logic](working-logic.md) for zero tests, sequents and
negative proof facts and [unique rules](unique-rules.md) for uniqueness.

```text
maskLaws       Closure (M f)
               M f x = (DIV ∘ f) ⊔ x
               M f BOT = DIV ∘ f
               Y (M f) = DIV ∘ f
               M (f ⊔ g) = M f ∘ M g
maskStrict     Strict (M f)    ↔ f = BOT
maskUnique     Unique (M f)    ↔ NStrict f
               NUnique (M f)   ↔ Strict f
maskPositive   Z(f) ⊢ Z(g)     ↔ M g ≤ M f
maskNegative   Bad(Z(f),Z(g))  ↔ M g ≰ M f
```

The older direct test `g ≤ DIV ∘ f` uses fewer new applications.
A reason to try the mask version is that native composition and closure
rules can then act on the same objects.

## Restrictions below identity

Use `H` for the [restriction hull](deflation-restrictions.md) and
`A = B K` for padding. The two bundles in
[WorkFusionRules](../Hstar/Oracle/WorkFusionRules.lean) use no new
relation. `Fusion.deflations` consists of the following laws.

    H (p ⊔ q) = H p ⊔ H q
    p ≤ I           ⇒ H p ≤ I
    p ≤ I           ⇒ (H p = p  ↔  p ∘ A ≤ A ∘ p)
    p ≤ I, q ≤ I    ⇒ H (p ∘ q) = H p ∘ H q
    p ≤ I, q ≤ I    ⇒ p ∘ q = q ∘ p
    p ≤ I, q ≤ I    ⇒ p q = (p I) ∘ q
    p ≤ I, q ≤ I    ⇒ (p ∘ q) I = (p I) ∘ (q I)

`Fusion.scopes` uses the last three restriction laws in the first
section with `r = H p`, guarded by `p ≤ I`.

```sh
lake build Hstar.Oracle.WorkFusionRules Hstar.Oracle.WorkMaskRules
lake env leanchecker Hstar.Oracle.WorkFusion Hstar.Oracle.WorkFusionKeys
```
