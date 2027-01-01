# Literal functions and finite proof tests

We can erase a function's syntax entirely when its chosen calls
identify the required class. A separate [sampling method](#two-questions-four-possible-programs)
keeps only the answers to selected questions about any proof. Sampling
uses the host checker to compute those answers.

## Literal functions

[Cases](../Hstar/KernelQuote/Cases.lean) gives a direct compiler for
functions with a finite input type. A case program accepts a literal
argument and returns its branch by reduction. Branches may be arbitrary
programs, including quotations. Thus we can lower an input without
first lowering the rest of the theorem.

* `exists_iff` characterizes finite types by a single finite template
  capable of selecting **arbitrary independent** branches. Every input
  must occur in the template. This imposes no bound on what an individual
  program on an infinite type can compute.
* `pi` builds another case program for dependent functions with finite
  input and finite fibers. It calls the function at each input and
  branches on the answers. This works recursively at higher types.
  `piWith` allows any fixed implementation per function value.
  `canonicalize` compiles a program that recovers that implementation
  from any other one reducing correctly on the literal arguments.
* `restrict` uses the answers on the input literals to rebuild a table.
  Two restrictions are provably equal exactly when the corresponding
  calls are provably equal. The analogous laws hold for semantic equality
  and order. In a nontrivial extension of the four separation rules,
  `interchangeable` recovers actual Lean equality of the implemented
  functions. This concerns Lean values with correct implementations.
  Relating arbitrary quoted expressions requires separate proofs.

For example, represent the single value of `Unit` by identity `I`.
Both `I` and the constant function `K I` implement the identity on
that input. An untyped caller can distinguish them. Restricting to
`Unit` sends both to `K I`.

The [executable Boolean example](../scripts/kernel_quote.lean) uses
`K` and `K I` for true and false. A higher-order caller accepts the
short representatives. These counts measure applications in the raw
expanded program. They exclude the case analysis in callers and do
not measure saturation.

| Lean function on Booleans | Table | Chosen implementation | Applications |
| --- | ---: | --- | ---: |
| Identity or double negation | 11 | `I` | 2 |
| Conjunction with false | 14 | `K (K I)` | 4 |
| Disjunction with true | 8 | `K K` | 1 |
| Negation | 11 | Table | 11 |

## When do the calls suffice?

[Trials.recoverable](../Hstar/KernelRun/Trials.lean) connects this
compiler to the [general quotient](kernel-quotation.md#when-can-application-be-literal).
Choose finitely many valid arguments, possibly from an infinite type.
Consider all valid functions for which those applications are valid.
The table stores the **class** of each answer.

The full function class is recoverable from the table exactly when
agreement on the calls implies source equality. Necessity holds even
for an unrestricted decoder. Sufficiency uses one finite program.
Enumerate possible functions, retaining each one whose answers match
at every selected argument. All checks use the same candidate. The join
of the **classes** of the survivors is precisely the desired class.
This includes equivalent spellings on which a chosen call is ill typed.

`relabel_proved` replaces answer classes by a short implementation with
an adapter when each literal result names the right class. `restore_literal`
recovers the original behavior. `replace` preserves derivability of every
positive convergence test. The decoder can be expensive, and we do not
infer a Horn proof of the full decoder equation from semantic equality.

**Even testing every numeral can miss a distinction.** Consider the
total Boolean function reporting whether a machine has halted on input
zero within the given number of steps. [Boolean.missed](../Hstar/KernelQuote/Boolean.lean)
proves that any sound enumerable proof search for equality to constant
false misses some true instance. Otherwise nonhalting would be enumerable.

`off_domain` shows the consequence if equality of program behaviors
must imply provability. For some machine, all numeral calls agree yet
an argument outside the numeral image distinguishes the programs.
`probe_off_domain` obtains a related obstruction from a computable
translation and a sound positive test accepting the constant false
program. Neither theorem requires this distinction when only derivable
target equalities must reflect source proofs.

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
