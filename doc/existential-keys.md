# A reusable existential key

Replace `Proof(Request q)` by `Proof(Hit (Spec q))` in the
[sixteen direct clauses](direct-formation.md).
[Cover.exact](../Hstar/Oracle/WorkCoverTransfer.lean) proves exactly
the same derivability for **every** goal under **any** additional
rules, even with contraposition. The extra application exposes a
predicate that can take part in ordinary reasoning. The smaller
unsplit key is still a useful control.

## Meaning and cost

Write `Cover p` for `Proof(Hit p)`. It expresses

    For every e there exists x such that p holds on (x,e).

It also requires that `p` decode on **all pairs**. It need not decode
on other inputs. This distinction in [Cover.read](../Hstar/Oracle/WorkCover.lean)
prevents an unsound inference from `Cover p` to `Form p`. There is no
assumption that a program can choose the witnesses.

Use the [working logic](working-logic.md) and let `False` be
`eq(K BOT,K TOP)`. The closed program `Hit` takes `p` to the proof
key for `R p ⊢ False`, where `R` rejects every witness. The closed
program `Spec` takes `q` to the [annihilator law](annihilators.md)
with its candidate collection as the first input. Their exact finite
definitions are `Cover.key` and [Cover.spec](../Hstar/Oracle/WorkCoverSpec.lean).
No additional predicate or function of positive arity is required.

Choose one form of the comprehension clause at a time.

    Form q   ⇒ Proof(Request q)
    Form q   ⇒ Cover (Spec q)

Alternatively keep the former and add the unconditional equation
`Request q = Hit (Spec q)`. Its proof uses just the audited computation
equations. Each displayed application needs a result class even if the
equation can supply its edge. The replacement can be preferable when
the one-step request value is hard to use after it is proved.

## Seven rules for witnesses

[Cover.logic](../Hstar/Oracle/WorkCoverLogic.lean) lets an implication
carry a witness to a new predicate. Write `t` for the second projection,
`I` for identity, `p & q` for pointwise pairing and `p[f]` for composition.

    Cover p, p ⊢ q             ⇒ Cover q
    Cover p, p ⊢ q[t]          ⇒ Valid q
    Form p, Valid (p[f & I])   ⇒ Cover p
    Cover (p & q)              ⇒ Cover p
    Cover (p & q)              ⇒ Cover q
    Cover (q[t])               ↔ Valid q

The second rule consumes a witness without mentioning it in the goal.
For example, `Spec q ⊢ r[t]` and `Cover (Spec q)` give `Valid r`.
The converse to the two projection rules would have to identify
independent witnesses. Even two separately satisfiable equations for
the first input can specify different constants.

## Eight order rules

[Cover.bounds](../Hstar/Oracle/WorkCoverBounds.lean) eliminates witnesses
in comparisons that depend monotonically on one side. Let
`l = BOT & I`, `u = TOP & I`, `Z f = eq(f,BOT)`, and `N`
denote logical negation. Each double arrow is two independent rules.

    Cover (ord(f,g[t]))       ↔ f[l] ≤ g
    Cover (ord(g[t],f))       ↔ g ≤ f[u]
    Cover (Z f)               ↔ f[l] = BOT
    Cover (N (Z f))           ↔ NStrict (f[u])

Use the least available witness on the left of a comparison and the
greatest on the right. In the last line the output is nonzero at
every environment exactly when it is nonzero at the least environment.
These are shortcuts for these particular forms. A general equality
between two expressions depending on the witness need not have a
solution at an endpoint.

## Review

The [replacement lemma](../Hstar/Oracle/WorkReplace.lean) transports
a positive output forward and its refutation backward across a proved
equation. `Cover.arithmetic` specializes the resulting equivalence to the
source translation. A fixed finite set of programs need not contain
the intermediate values used by that unbounded proof.

```sh
lake build Hstar.Oracle.WorkPortfolio
lake env leanchecker Hstar.Oracle.WorkCoverTransfer Hstar.Oracle.WorkCoverBounds
```
