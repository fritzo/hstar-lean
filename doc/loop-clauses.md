# Thirteen unary clauses with an orbit invariant

The [clause list](../Hstar/Oracle/LoopClauseSyntax.lean) keeps the first
eleven [iterator clauses](iterator-clauses.md) unchanged. The last two
express comprehension with a chosen membership test and comparison along
an orbit. The list uses four finite programs. The observer checks data,
the reader supplies rank iterators, the membership test supplies the
rank-zero entry for comprehension, and the scan reads each callback
along the orbit. The [direct clauses](direct-clauses.md) use these
same programs to compute conjunctions without auxiliary variables.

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

## Deriving formation and induction

The new rule also supplies equational induction. Assume the
[conversion basis](guarded-conversion.md) and two closed equations
for the decoder. Keep the notation of the [callback stream](loop-streams.md).

```text
k z = K                R (k ∘ s) = R inr
```

The second equation is exactly the required behavior on visited
states. In the proof calculus `D x` says that reading at `x` gives
the actual callback value. Thus [reading back](../Hstar/Oracle/LoopRead.lean)
the second equation gives the local decoding rule. Substitution in the
unfolding equation now proves `D z` and `D x ⊢ D (s x)`. The
[formation proof](../Hstar/Oracle/LoopGrowth.lean) does not need
the previous three formation equations.

To prove an equation for every datum, use the conjunction of domain
membership and the equation as invariant. Preservation is the induction
step and successor formation. For callbacks use the two sides of the
equation with the old environment fixed. The orbit clause makes the
two streams equal. Reading them at an arbitrary datum finishes the proof.
[Loop.Reduction.equation](../Hstar/Oracle/LoopInduct.lean) checks the
result. The more general `conclude` allows arbitrary ranked invariants.

The [rank computation](../Hstar/Oracle/LoopRanks.lean) uses the same
two closed equations to certify every iterator. [Loop.logic](../Hstar/Oracle/LoopReplay.lean)
then gives the logical rules. For the reverse direction,
[Loop.sound](../Hstar/Oracle/LoopModel.lean) needs semantic validation
of ranks, collection and the orbit rule. It works with arbitrary input
programs, including inputs that have no known conversion to canonical
iterators in the proof calculus.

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
lake build Hstar.Oracle.LoopClauseExact Hstar.Oracle.LoopInduct Hstar.Oracle.LoopRanks Hstar.Oracle.LoopModel
lake env leanchecker Hstar.Oracle.LoopClauseModel Hstar.Oracle.LoopClauseExact
```
