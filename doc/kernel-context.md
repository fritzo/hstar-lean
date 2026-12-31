# How much syntax may a translation erase?

Two open expressions can share a representation if they give the same
answers in every surrounding expression. For positive program tests this
is an exact semantic bound. The main construction represents each
expression by a program that consumes its future contexts one at a time.

## A small counterexample

Closing over an expression can change which binder it refers to. Consider
the two loose indices 0 and 1. Neither proves `True → False → True`
in the empty context. Wrap each first in a lambda binding `False`,
then in one binding `True`. Index 1 now gives the outer hypothesis
and succeeds. Index 0 gives the inner hypothesis and fails.

```sh
lake build Hstar.KernelQuote.Realization Hstar.KernelQuote.Sample
lake env lean scripts/kernel_context.lean
```

This host replay uses the pinned Lean kernel. An equality safe for a
particular observation can fail when reused under a binder. A database
that merges subterms needs to say which uses the merge supports.

## Take all future uses as the representation

A frame is a constructor with one expression field left open. [Frame](../Hstar/KernelQuote/Frame.lean)
covers all eleven positions in application, lambda, dependent function
types, lets, metadata and projections. Fixed fields include the other
expressions. Filling the hole is raw syntax construction, so an enclosing
binder can capture a loose index.

A word is a sequence of frames from the inside out and a final theorem
header. [ask](../Hstar/KernelQuote/Context.lean) performs those
constructions, then submits the resulting expression against that goal.
The choice of acceptance relation is a parameter. Ill-shaped words fail.

For an expression `x`, define `view x` as the join of the quotations of
all successful words. The join initially lives in the observation completion.

* `view_le` identifies Scott order with inclusion of successful contexts.
  `view_eq` identifies equality with agreement on every answer.
* `compatible` proves compatibility in each constructor position.
  `view_application` changes both children, one at a time.
* `adequate` recovers the original judgments and `greatest` proves
  maximality. Every relation preserved by wrapping a frame and preserving
  positive answers is contained in this order.

The surprisingly short operation is [after_row](../Hstar/KernelQuote/Residual.lean).
Write `BOT` for divergence and `match a` for a program returning the
identity on the exact quotation of letter `a`, diverging on other letters.
With `fill a x` denoting a single wrapping step,

```text
view (fill a x) = view x BOT (match a)
```

A nonempty word passes its head and tail to the second argument.
The test consumes the head and returns the tail on success. The joined
words are in **function position**, where application distributes over
joins. This is why no general assumption of distributivity in the argument
is needed. Frame tests can still be very large, since they contain the
other fields of that constructor. This law handles a fixed frame. A single
binary program combining two already erased children is a further question.

## Semantic equality and provable equality

[Frontier](../Hstar/KernelQuote/Frontier.lean) separates two obligations.
`provable_bound` requires only substitutivity of provable program equality
under the allowed frames and observations. If equality is derivable then
the views must agree. A semantic equality unknown to the rules need not
by itself trigger that argument.

For the success judgment `NLESS (test x) BOT` there is a stronger result.
By [completeness for convergence](quoted-search.md), even *unproved*
semantic order must preserve observations. `semantic_bound` shows this
for every encoding whose frames act by programs. This particular judgment
leaves no room to hide an unsafe identification in the gap between
semantics and provability.

## What if the Horn rules keep growing?

For a fixed source judgment, allowing **every sound extension** closes
the semantic gap on the chosen target claim. This is the scope of
[robust_iff](../Hstar/KernelQuote/Stability.lean). A translation into a
single claim is exact under all such extensions precisely when

1. each positive source instance has a deduction in the base, and
2. semantic truth of the target claim implies the source judgment.

The proof of necessity adds just the true target claim as a ground
fact. Any hidden false positive would then become derivable.
Sufficiency uses weakening and soundness. For a fixed target theory,
or a restricted family of permitted future laws, the ground extension
argument may no longer apply. This is a design choice about the
translation contract. It makes no assumption of completeness for the
whole semantic theory. `matrix_truth` instantiates the result on the
[finite signed compiler](kernel-matrix.md).

## Finiteness and its cost

[realization](../Hstar/KernelQuote/Realization.lean) attains that bound
with one uniform finite program if success on expression and context
requests is recursively enumerable, including rejection of malformed
words. [profile_finite](../Hstar/KernelQuote/Profiles.lean) enumerates
words and retains each original word on success. `Represents.check`
recovers an actual signed deduction. `Represents.frame` and
`Represents.order` are semantic results. No completeness for deriving
all true profile equalities follows.

The condition for `kernel_view` concerns context checking. It has not been
discharged for Lean's opaque kernel. The construction also begins with
a full quotation and may perform unbounded work. It describes how coarse
the meaning can be. A smaller term in a finite equivalence graph requires
a separate argument.

[Finite selections](kernel-literals.md) achieve literal program equality
for any chosen list of questions, including the example above.
