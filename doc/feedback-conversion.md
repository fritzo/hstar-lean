# Ground equations for proof feedback

Two closed equations added to the [six audit laws](guarded-conversion.md)
suffice to erase all three [imports](feedback.md#what-can-be-removed).
Two more uniform equations and one equation for the data guard let
[a single export](pointwise-restrictions.md) simulate all six exchanges.
On the binary tree presentation, this gives eleven closed equations
in addition to substitution, constants and ordinary congruence.

[`trees_one_export`](../Hstar/Oracle/AuditFeedbackSection.lean) checks
the simulation, exact ground conversion after every finite log, translation
from the [classical arithmetic source](source-arithmetic.md), and truth
of provable targets under every assignment. Lean names here are relative
to `Hstar.Observation.Completion.Reflection.Audit`.

## The two equations for imports

The equations make join compatible with composition and give it a
right unit. Write `S f g x = f x (g x)`, `K x y = x`, `I x = x`,
`C f x y = f y x`, `B f g x = f (g x)`, `f ∘ g = B f g` and
`J f g = f ⊔ g`. Application associates left and composition right.
The program `DIV` fixes the least behavior `BOT` and sends every other
input to the greatest behavior `TOP` in the intended model.
[JoinLaw](../Hstar/Oracle/AuditFeedback.lean) uses these two pairs,
abbreviating `S ∘ (B J)` by `L` and `K (DIV BOT)` by `E`.

```text
(B B) ∘ J = C (B ∘ L ∘ B) B
C J E     = I
```

Applying the first equation to `f`, `g` and `u` gives
`(f ⊔ g) ∘ u = (f ∘ u) ⊔ (g ∘ u)`. Applying the second to `f`
gives `f ⊔ E = f`. This particular choice of unit also proves strictness.
Write `d = DIV BOT`. Unfolding the fixed point once gives
`d = BOT ⊔ K d`. Since `K d = E`, the right unit gives `d = BOT`.
Thus `E = BOT` and `DIV ∘ BOT = BOT`.

`Generated.unit_iff` proves that, over any ground extension of the
six laws, the second equation is equivalent to the two closed equations
`C J BOT = I` and `DIV ∘ BOT = BOT`. In particular, strictness is
accounted for in the unit assumption. `join_iff` gives a separate
semantic equivalence in every extensional combinatory algebra with
bottom absorption. The two equations are equivalent to the three
order schemes quantified over the whole carrier. The two evaluation
schemes already follow from the six audit laws by `evaluation`.

## How much is required?

Neither equation can be removed from this pair while retaining all
five conversions. The [countermodels](../Hstar/Oracle/AuditFeedbackModels.lean)
change the interpretation of the join symbol in the algebra of behaviors.
Here `⊔` denotes the original join, and `TOP` the original greatest
behavior.

* For `unit_needed`, interpret `J` by bottom. Distribution holds but
  `J I BOT = I` fails. Both finite bound programs denote bottom in
  this interpretation, which satisfies the required absorptions.
* For `distribution_needed`, use `H x y = x ⊔ y ⊔ y TOP` as the
  interpretation of `J`. The unit equation holds. Distribution fails
  with `f = BOT`, `g = I` and `u = BOT`.
* For `application_gap`, interpret `J f g t = H (f t) (g t)`. Both
  equations hold. Yet `(J f g) t = J (f t) (g t)` fails already for
  `f = BOT`, `g = K I` and `t = BOT`.

Thus a theory already using the shorter pointwise law `J = L` can
derive the first equation by `Generated.distribute_of_pointwise`.
That law is strictly stronger here. The separations concern these
conversions. They leave open other ways to erase the import rules.

## From three exports to one

Three additional closed pairs suffice for all four section schemes.
Write `G` for the comparison guard, `t` for the test on the data orbit
and `P` for the section defined by `P f x = G f (t x)`.

```text
C J     = J
I ⊔ DIV = DIV
G ∘ P   = G
```

The first gives commutativity. Composing the second with a program
`p` gives `p ⊔ (DIV ∘ p) = DIV ∘ p` by distribution. Evaluation alone
gives `C P = C G ∘ t`. Applying the last equation to `f` gives
`G (P f) = G f`. Only this last pair depends on the data.
[`section_support`](../Hstar/Oracle/AuditFeedbackSection.lean)
accepts any derivation of that pair from the selected equations.
The tree example supplies it as a closed fact justified by the orbit
proof in the completion.

## Scope of the reduction

[`imports`](../Hstar/Oracle/AuditFeedbackGround.lean) proves that
removing imports preserves both the derivable program equalities and
the unary proofs in the eight-equation theory. The single export
theorem in the eleven-equation theory gives a simulation in one
direction. Neither theorem counts work in a bounded search.

The construction replaces the background equations with the six laws
and the selected closed pairs. After a log of exchanges, also allow
its recorded equations. `same_criterion` proves that this ground
calculus gives exactly the program equalities in that log if and only
if it decodes the seed. On canonical trees the seed computes directly.
Soundness of the recorded facts still requires a reachable log.

```sh
lake build Hstar.Oracle.AuditFeedbackSection Hstar.Oracle.AuditFeedbackModels
lake env leanchecker Hstar.Oracle.AuditFeedback Hstar.Oracle.AuditFeedbackGround Hstar.Oracle.AuditFeedbackSection Hstar.Oracle.AuditFeedbackModels
```
