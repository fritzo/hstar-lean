# From binary streams to the existing proof predicate

One fixed pair of finite programs turns [success on every binary
stream](binary-search.md) into an equation with a single finite
witness. The same check is sound on arbitrary completed witnesses.
The rule taking a proved equation to the existing existential key is
**conservative** over the compact annihilator foundation. Six short
rules using that key have separate soundness proofs.

## Why the witness can be so small

Use application by juxtaposition. Write `BOT` and `TOP` for the least
and greatest programs, `K` for constant functions, `I` for identity,
`P` for pairing and `∘` for composition. The program `DIV` maps
`BOT` to itself and every other value to `TOP`.

A depth is written as a finite Scott list of copies of identity.
Use the [uniform observer for vectors](dependent-presentations.md)
with Boolean actions, transition `P` and initial state `BOT`. Write
`tower x` for the resulting observer at depth `x`. It compares
functions on all finite prefixes at this depth. With `done` the
[traversal of the list spine](observed-lists.md), the two finite
programs have the following behavior.

```text
judge f x = P (done x) (tower x (DIV ∘ f))
expect x  = P I        (tower x (K TOP))
```

A depth suffices exactly when these agree. For any completed `x`
with `done x = I`, the program `tower x` is equal to one at a genuine
finite depth. The fold ignores the payload and needs no reconstruction
check. This removes a potentially large guard.
See [recover_depth](../Hstar/Oracle/PowerWitness.lean),
[compare](../Hstar/Oracle/CantorPower.lean) and
[certified and finite](../Hstar/Oracle/CantorCheck.lean).

## The rule that can be eliminated

Fix any finite terms `a` and `b`. The program `key a b` packages the
claim that `a f x = b x` for some `x`. It uses the ordinary proof
predicate and the [existential key](existential-keys.md). The
witness is the first field of an extended environment. Its second
field is unused.

```text
a f w = b w   implies   Proof (key a b f)
```

Only `f` and `w` vary. To remove the rule, assume the rejection of
every solution. Pull the elimination rule for rejection back along
the environment extended with the given witness. Reflexivity and
the supplied equality prove the instance, yielding a contradiction.
This argument also works for witnesses depending on the old
environment when the equation is proved as a program identity.

[WitnessCut](../Hstar/Oracle/WitnessCut.lean) gives the logical step.
[WitnessRule](../Hstar/Oracle/WitnessRule.lean) transports an equality
from the ambient Horn derivation, which can use other rules.
[WitnessKey](../Hstar/Oracle/WitnessKey.lean) proves the meaning of the
finite key and [Witness.conservative](../Hstar/Oracle/WitnessElimination.lean)
proves that the rule preserves every signed consequence under arbitrary
extensions in the formal calculus. Its equality premise has no
opposite literal in that calculus.

## Candidate shortcuts

Specialize `a` and `b` to `judge` and `expect`. Write `Live f` for the
resulting proof fact and `NLESS` for failure of information order
`≤`. Abbreviate the two residuals by `f0 = f ∘ (P (K I))` and
`f1 = f ∘ (P K)`.

```text
NLESS (f BOT) BOT     implies Live f
Live f0 and Live f1   imply   Live f
Live f                implies Live f0
Live f                implies Live f1
Live f and f ≤ g      imply   Live g
Live f                implies NLESS f BOT
```

[Work.Cantor.sound](../Hstar/Oracle/CantorWork.lean) checks these
rules in the intended model. The key can be a single named program,
though naming it has a cost. The six shortcuts have no general
elimination proof here. In particular, two existential witnesses may
supply different depths. An internal derivation combining them must
justify a common depth or change the witness representation. Even the
eliminable witness rule requires the instance equation to be derived.
Semantic success alone supplies no such proof.

The [two-rule cost](binary-search.md) counts an abstract deductive
resource. It supplies a candidate replay and no measurement of finite
saturation.
