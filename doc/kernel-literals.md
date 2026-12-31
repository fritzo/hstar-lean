# A finite fragment with literal proof representations

Fix the questions that a piece of proof syntax must answer. It can be
replaced by a join of ordinary projections, with provable equality
**exactly** when the answers agree. This covers every Lean expression
for those questions. Computing the original answers still calls the
host checker.

## Two questions, four possible programs

Use the two [context](kernel-context.md) questions from
[the replay script](../scripts/kernel_context.lean). Place the expression
under an outer binder of type `True` and an inner binder of type `False`.
Ask if the result proves `True → False → True` and `True → False → False`,
in that order. Here `K` is first projection, `I` identity, `K I` second
projection, `BOT` divergence and `⊔` join. Two successes would give
`K ⊔ K I`.

| Input | First | Second | Literal |
| --- | --- | --- | --- |
| Index 0 | no | yes | `K I` |
| Index 1 | yes | no | `K` |
| `True.intro` | yes | no | `K` |
| Index 2 | no | no | `BOT` |

Now ask whether the original input proves `True` with no binders.
The two inputs represented by `K` disagree. The new answer cannot be
computed from this representation. Keep the originals or enough further
observations if the selection might change. Two different selections
may use the very same literal with different meanings. The selection
belongs to the translation interface.

```sh
lake build Hstar.KernelQuote.Sample
lake env lean scripts/kernel_context.lean
```

## What is proved

Every fixed finite selection has an executable compiler. For each
successful question include the corresponding projection of the entire
argument list. To read a bit, supply identity at that position and
divergence elsewhere. The order is subset inclusion.

* [Table.kernel_sample](../Hstar/KernelQuote/Sample.lean) gives both
  directions of proof checking on a selected goal. `Table.sample_check`
  covers arbitrary surrounding frames. These results have **no**
  recursive enumerability premise. Sampling calls the kernel when making
  the literal, so this alone cannot replace the kernel.
* [Table.meaning and Table.proved](../Hstar/KernelQuote/Literal.lean)
  identify semantic and derivable equality with answer agreement for
  the same ordered selection. Equal answers produce exactly the same
  syntax. Unequal answers separate by application.
* [Table.permute](../Hstar/KernelQuote/Reindex.lean) drops, repeats or
  reorders questions by application alone. `Table.shift` wraps a frame
  if the source selection contains the corresponding prefixed questions.

## Which operations survive erasure?

[Table.implements](../Hstar/KernelQuote/Selection.lean) gives a necessary
and sufficient condition for a new program to compute desired finite
program outputs from a literal. On all attainable inputs, inclusion of
answer sets must imply information order of outputs. `Table.transport`
specializes this to changing the selection. `Table.additional` specializes
it to a new success test `NLESS (f x) BOT`, meaning the result of applying
`f` to `x` does not lie below divergence.

The proof uses one representative of each attainable pattern.
[Table.emit](../Hstar/KernelQuote/Extension.lean) joins the outputs of
all representatives whose positive requirements hold. The current
pattern occurs and monotonicity bounds every other contribution. This
is an executable construction given a covering list. The existence
proof does not compute that list for an infinite input domain. Worst
case size is exponential in the number of selected questions.

## Allowing both operands to vary

[Signed comparisons](kernel-matrix.md) can recover any property
constant on the retained answer patterns. A negative comparison
between two monotone programs can detect a missing bit.
