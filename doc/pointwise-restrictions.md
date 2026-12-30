# One rule for exporting program equations

Identity, zero sets and generated data admit the same export rule.
[Feedback.one_export](../Hstar/Oracle/FeedbackSingle.lean) checks
a replacement for all [six exchanges](feedback.md), translation
from [full second-order arithmetic](source-arithmetic.md) and
truth of proved arithmetic targets under every assignment.
It uses the four existing data facts, one new unary predicate and
the program equations below. No new binary relation is required.

## The rule

A program `P` restricts a function to the points where evaluation
survives projection. Write `I x = x` and `C f x y = f y x`. Its domain
is the equation

```text
C P x = C I x
```

Both sides take a function `f` as their next argument. Thus the
equation says exactly that `P f x = f x` for every `f`. Write
`eq(f,g)` for the query comparing `f` and `g` at the current argument
and `p |- q` for the unary proof fact expressing entailment.
The [single export](../Hstar/Oracle/FeedbackScope.lean) reads

```text
Scope P      eq(C P, C I) |- eq(f,g)
------------------------------------
             P f = P g
```

The meaning of `Scope P` is that comparison of `P f` with `P g` in
program order is equivalent to pointwise comparison of `f` with `g`
on this domain. The forward implication always holds. The reverse
implication is a genuine condition. It makes `P` idempotent, and
agreement after projection persists under postcomposition by any
program. [Samples.Restriction](../Hstar/Oracle/SamplingProjection.lean)
checks these properties in the completion.
A [pair of program equations](substitution-guards.md) now tests this
property exactly for restrictions supported on selectable data.

## A small collection of certificates

Three introductions suffice to recover all prior exchanges.
Write `⊔` for join, `J f g = f ⊔ g` and `∘` for composition.
The program `DIV` fixes the least behavior `BOT` and sends all other
inputs to the greatest behavior `TOP`.

| Program with a scope certificate | Domain |
| --- | --- |
| `I` | All inputs |
| `J (DIV ∘ p)` | Inputs where `p` returns `BOT` |
| `P f x = G f (t x)` | The generated data |

Here `G` is the [orbit guard](guarded-arithmetic.md) and `t` its
diagonal test. The last construction works more generally for
every [enumerator and equality test](data-projections.md) satisfying
the data interface. The two orbit equations are sufficient to
instantiate the theorem for arithmetic. A different presentation
of the same guard can use [Samples.diagonal_of](../Hstar/Oracle/SamplingProjection.lean)
by supplying the equation `G f (t x) = f x` on its data.

The slightly more general [Samples.Exact](../Hstar/Oracle/Sampling.lean)
allows a parameter other than the point itself to recover evaluation.
[Samples.join_exact](../Hstar/Oracle/SamplingMask.lean) proves that
even with this latitude, `J h` qualifies exactly when
`DIV ∘ h = h`. Indeed evaluating at the bottom function shows that
any recovering parameter is a zero of `h`, and evaluating at identity
shows that it must be the very point recovered. Hence `h` and
`DIV ∘ h` agree at all such points. If those points determine the
result of projection, the claimed equation follows.
In particular `J I` is an extensive idempotent that fails the test.

## What the replacement costs

The [simulation](../Hstar/Oracle/FeedbackPrepare.lean) uses the
[five import laws](feedback.md#what-can-be-removed) and
[four additional equations](../Hstar/Oracle/FeedbackSection.lean).
The last two use the particular projection `P`, guard `G` and test
`t` for generated data.
The [ground conversion proof](feedback-conversion.md) bounds the
additional cost by three closed equations.

```text
p ⊔ q           = q ⊔ p
p ⊔ (DIV ∘ p)   = DIV ∘ p
C P             = C G ∘ t
G (P f)         = G f
```

For example, let `M = J (DIV ∘ p)`. Under `eq(C M, C I)`, evaluating
both sides on `BOT` gives `DIV ∘ p = BOT` at the current input.
The second equation forces `p` to return bottom there. This lets
us use a proof that every zero of `p` is a zero of `q`. Exporting
gives `M q = M BOT`, hence `q ≤ DIV ∘ p`. This argument is internal
to the finite proof system.

The translation is one-way. A certificate for another domain
could make additional equations available. Arithmetic already
translates before the first export. The purpose of an export is
to make deductions available to ordinary program congruence.
The shared rule trades specialized clauses for a uniform premise
and new applications. Its proof gives no performance ranking on
a fixed finite set of programs.

```sh
lake build Hstar.Oracle.FeedbackSingle
lake env leanchecker Hstar.Oracle.SamplingMask Hstar.Oracle.FeedbackSingle
```
