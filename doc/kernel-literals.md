# A finite fragment with literal proof representations

Fix the questions that a piece of proof syntax must answer. It can be
replaced by a join of ordinary projections, with provable equality
**exactly** when the answers agree. This covers every Lean expression
for those questions. Computing the original answers still calls the
host checker.

## Two questions, four possible programs

Fix two tests on closed programs. Use the first projection `K` for
success on the first test, and the second projection `K I` for success
on the second, where `I` is identity. Take their join for two successes
or divergence for none. The resulting order is exactly inclusion of the
answer sets. A new test distinguishing inputs with equal answers
cannot be recovered from those two bits. The full
[nameless program](kernel-quotation.md) remains available for re-testing.

## What is proved

Every fixed finite selection has an executable compiler. For each
successful question include the corresponding projection of the entire
argument list. To read a bit, supply identity at that position and
divergence elsewhere. The order is subset inclusion.

* [Table.kernel_sample](../Hstar/KernelQuote/Literal.lean) gives both
  directions of proof checking on a selected goal. `Table.sample_check`
  covers arbitrary surrounding frames. These results have **no**
  recursive enumerability premise. Sampling calls the kernel when making
  the literal, so this alone cannot replace the kernel.
* [Table.meaning and Table.proved](../Hstar/KernelQuote/Literal.lean)
  identify semantic and derivable equality with answer agreement for
  the same ordered selection. Equal answers produce exactly the same
  syntax. Unequal answers separate by application.
* [Table.permute](../Hstar/KernelQuote/Literal.lean) drops, repeats or
  reorders questions by application alone. `Table.shift` wraps a frame
  if the source selection contains the corresponding prefixed questions.

## Can the two selectors represent every classical Boolean?

**A computable compiler must sometimes lose the distinction between a
question and its negation if settled answers are literally the selectors.**
Consider the question “Does machine `c` return zero on input zero?” Compile
it and its negation separately to finite programs. Require only that a
return value of zero gives `K` and `K I`, respectively, and a return value
of one gives the reverse. [Boolean.collapse](../Hstar/KernelQuote/Boolean.lean)
proves there is a machine for which both translations denote `BOT`
(divergence). Even the single question must sometimes denote `BOT`
by `Boolean.forced_bottom`. This rules out the literal conditional law
`b K K = K` on all such translations.

The proof races two probes. By sequentiality, any program `b` other than
`BOT` converges on at least one of `b TOP BOT` and `b BOT TOP`, where
`TOP` is the greatest program. Each selector converges on just its own
side. A machine can observe its own translations and return the answer
contradicting the first successful probe. At a computability fixed point,
none of the four probes can succeed.

The collision matters even if the Horn calculus cannot prove it.
`Boolean.no_comparison` rules out any Boolean comparison acting on the
two behaviors. It would have to return true for a question compared
with itself and false for that question compared with its negation.
When both behaviors are `BOT`, those calls have identical inputs.

**A separate partial selector works.** Given an effectively enumerable
equivalence on finite trees and two inequivalent trees for truth and
falsehood, [Boolean.realize](../Hstar/KernelQuote/Boolean.lean) preserves
the equivalence exactly as program equality. The finite program
`selectorOf` reads the two distinguished trees from the equivalence
class. It returns `K`, `K I`, or `BOT` when neither tree occurs. The
original program still distinguishes unrelated unresolved questions.
This assumes the source equivalence and its enumerability. It does not
establish those hypotheses for a translation of the Lean kernel.

## Which operations survive erasure?

[Table.implements](../Hstar/KernelQuote/Selection.lean) gives a necessary
and sufficient condition for a new program to compute desired finite
program outputs from a literal. On all attainable inputs, inclusion of
answer sets must imply information order of outputs. `Table.transport`
specializes this to changing the selection. `Table.additional` specializes
it to a new success test `NLESS (f x) BOT`, meaning the result of applying
`f` to `x` does not lie below divergence.

The proof uses one representative of each attainable pattern.
[Table.emit](../Hstar/KernelQuote/Selection.lean) joins the outputs of
all representatives whose positive requirements hold. The current
pattern occurs and monotonicity bounds every other contribution. This
is an executable construction given a covering list. The existence
proof does not compute that list for an infinite input domain. Worst
case size is exponential in the number of selected questions.

## Allowing both operands to vary

[Signed comparisons](kernel-matrix.md) can recover any property
constant on the retained answer patterns. A negative comparison
between two monotone programs can detect a missing bit.
