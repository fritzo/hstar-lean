# Thirteen unary clauses with an orbit invariant

The [clause list](../Hstar/Oracle/LoopClauseSyntax.lean) keeps the first
eleven [iterator clauses](iterator-clauses.md) unchanged. The last two
express comprehension with a chosen membership test and comparison along
an orbit. The list uses four finite programs. The observer checks data,
the reader supplies rank iterators, the membership test supplies the
rank-zero entry for comprehension, and the scan reads each callback
along the orbit.

## Comprehension

The clause uses ten program variables and sixteen equality premises.
Two variables encode the input entry. Each of four conjunctions uses
two more variables. The observer checks both inputs and two further
equations identify the labels computed from their iterators. These
checks construct the two implications, their conjunction and its
restriction to data. The conclusion refutes universal rejection.

## The orbit clause

The final clause uses four equality premises and three proof premises.
The first four variables encode a context `p` and an invariant `q`.
The next four supply a seed `z`, a step `s` and two callbacks `u` and
`v`. Two further variables witness one conjunction `t` of the context
pulled back along the second projection and the invariant. The four
equations check this conjunction as above.

Write `p ⊢ q` for the unary predicate on the paired keys of the two
entries. Write `q[f]` for pullback along a program `f`, and `eq(f,g)`
for the rank-zero equation entry. The final clause has the following
proof judgments.

| Role | Judgment |
| --- | --- |
| Initial state | `p ⊢ q[beginAt z]` |
| Preservation | `t ⊢ q[forward s]` |
| Callback agreement | `t ⊢ eq(call u, call v)` |
| Conclusion | `p ⊢ eq(observe z s u, observe z s v)` |

Here `beginAt z` pairs the seed with the current environment, and
`forward s` steps the first component while keeping the second.
`call u` applies the callback at the environment to the current state.
`observe z s u` composes the scan applied to `z` and `s` with `u`.
Both callback comparisons are encoded within proof judgments.

## Exactness

In `Hstar.Observation.Completion.Reflection.Loop.Clauses`,
`shared` checks the eleven common clauses by definitional equality.
[`all_keys`](../Hstar/Oracle/LoopClauseExact.lean) equates the least
closed predicate with the [inductive rules](../Hstar/Oracle/LoopProof.lean)
on every quotient key for arbitrary parameters. On raw programs
`library_iff` assumes exactly that the supplied list of equations
generates program equality in both directions. Interpreting the
observer, scan and membership test requires separate semantic results.

```sh
lake build Hstar.Oracle.LoopClauseExact
lake env leanchecker Hstar.Oracle.LoopClauseModel Hstar.Oracle.LoopClauseExact
```
