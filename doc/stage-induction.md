# Fixed-point induction from membership

One [indexed set model](callback-sets.md) can support induction on all
recursive programs at once. The extra assertion connects stages of
recursion to membership. It yields a checked deduction of an ordinary
program equation from two closed facts over the annihilator core.

## The export

[Clock.y_comp_detect](../Hstar/Oracle/StageExport.lean) concludes a
`Work.Proves` equality of closed programs. Write `Y` for the least
fixed-point combinator, `BOT` for the least program, and `DIV` for the
test which sends `BOT` to itself and every other program to the greatest
program. Composition is written `∘` and `B` is the program representing
composition. The equation is

```
Y ∘ (B DIV) = DIV ∘ Y.
```

Applied to an arbitrary program `f`, the left side finds the least fixed
point of `DIV ∘ f`. The right side tests the least fixed point of `f`.
The two have the same answer. This is the law also checked directly as
`y_comp_zdetect` in [CompletedWorkZ2](../Hstar/Pomagma/CompletedWorkZ2.lean).

The exact bundle is `Clock.bridge b`, where `b` selects a presentation
of the annihilator core. [Clock.certified_bridge](../Hstar/Oracle/StageExport.lean)
certifies it in the completion. The two additional facts play different roles.

* `Clock.premise` asserts existence of the table universe with stages.
  [Clock.zfc](../Hstar/Oracle/StageTheory.lean) retains the lower bound
  for Zermelo–Fraenkel set theory with choice.
* `Clock.base` gives identity application, fixed-point unfolding,
  postcomposition by the test, and its elementary zero and equality
  laws. It contains no induction principle.

The derivation uses unfolding in one direction of
`Y f = BOT` iff `f BOT = BOT`. The converse uses the derived induction
principle. Testing the two fixed points now reduces to the elementary
zero laws. [FirstOrder.exportCompose](../Hstar/Oracle/FirstOrderExport.lean)
specializes the universal equality to the identity environment and
reflects it back into program algebra.

## How stages work

The witness includes a set `a` and one program `t` that takes a point
`x` and a recursion `f` to a stage `t x f`. The observer `r` is any
program. Say that `r` **changes** at `u` when `r u ≠ r BOT`. The
[three requirements](../Hstar/Oracle/StageInduction.lean) are these.

1. The observer changes at `Y f` iff it changes at some stage in `a`.
2. If it changes at a stage `x` in `a`, it changes at `f (t y f)`
   for some member `y` of `x` in `a`.
3. Some table in the stock has diagonal on `a` precisely the stages
   where it changes.

Suppose `r u = r BOT` implies `r (f u) = r BOT` for every `u`. If the
observer changes at the limit, form the nonempty **set** of changes
by taking the image of `a` under the partial identity selected by
the table. Foundation yields a member with no earlier change.
Requirement 2 and the assumed implication contradict this.
[Clock.derive_induction](../Hstar/Oracle/StageTheory.lean) proves the
resulting universal assertion in the Horn calculus.

## Why a single table of stages exists

Finite membership paths suffice. Choose an inductive set for `a`.
Let `t x f` be the join of the finite iterates of `f` from `BOT` at
all lengths of paths starting at `x` and staying in `a`. Length zero
is always available. The stages themselves are programs in `f`.

[Stages.limit and Stages.unfold](../Hstar/Oracle/StageObservation.lean)
prove the observation laws. Application preserves directed joins.
A change occurs as soon as a finite iterate exceeds the initial
observation in the sense of failing to lie below it. Monotonicity
makes all subsequent iterates fail too. Thus for each external `r,f`
the changing vertices are either empty or those admitting a path of
a particular finite length. That subset is small by repeated
[filtering by intersection](../Hstar/Oracle/MembershipDepth.lean).
A constant membership row for the subset supplies the requested
diagonal. No appeal to comprehension for arbitrary external predicates
is hidden here, even if the model has nonstandard integers.

The argument gives [one completed program](../Hstar/Oracle/StageModel.lean)
for all observers and all recursions. As with the membership witness,
existence does not imply finite definability of that program.

## Scope

This example tests whether the two directions of the interpretation can
meet. The proof uses partial images and Foundation, together with the
explicit stage assertion linking the sets to programs. The direct proof
is much shorter. There is no claim that this equation requires set
theory, or that a bare existential model of set theory validates every
native rule. The step from first-order implication to existence of a
Horn proof uses classical countermodel construction.

[Conservative rule additions](conservative-stages.md) use the same
membership stages for signed inequalities and future theory extensions.
