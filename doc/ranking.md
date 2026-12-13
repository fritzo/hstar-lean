# Finite certificates of well-foundedness

[Ranking.lean](../Hstar/Oracle/Ranking.lean) answers a restricted
question from [implicit observability](implicit-observability.md).
Can a finite computation discover and check a justification for
induction over infinitely many, possibly infinitely branching, calls?

## Transition language

Fix a natural number `d` of counters. A state assigns a natural number
to each position from zero through `d - 1`. A rule independently
constrains each counter's next value relative to its current value.

| Entry | Constraint |
| --- | --- |
| `drop` | strictly smaller |
| `weak` | smaller or equal |
| `free` | any natural number |

A system is a finite list of rules. A child state is allowed when
one rule covers all counters simultaneously. Write `Step rs y x` when
`y` is an allowed child of `x` under the list `rs`. The question is
whether every state is accessible, meaning that induction on its
children is valid. A decision about all states can differ from a
decision about a particular starting state.

## Two independently checkable outcomes

A positive certificate is a list of counter indices in priority order.
For each index, `check` rejects any remaining rule marked `free` there,
then discards all rules marked `drop` there. At the end no rule may
remain. By `sound`, nested induction on these counters suffices. Their
values need no common numerical bound.

To discover a certificate, `synthesize` repeatedly chooses the first
safe column that discards at least one rule. Each pass removes a rule,
so the number of rules bounds the number of passes. Trying other
orders is unnecessary. The reason is the negative certificate.

Suppose search stops with rules left. Every counter that can strictly
decrease in these rules has a reset somewhere in the same list.
Use that list as a schedule and compute the starting state backwards,
targeting zero at the end. At a strict decrease add one unit of
credit, at a weak step keep the credit, and at a reset discard it.
The resulting state is `seed`. Repeat the backwards calculation with
this seed as the target. The starting state stays identical because
every counter with a strict decrease encounters a reset. The others
still require zero credit.

Thus the remaining rules can run in order and return to the seed.
Check that the list is nonempty and drawn from the input and that
the backward calculation returns its target. Theorems `failure` and
`inaccessible` establish this construction and its consequence.
The exact decision theorem is `Hstar.Ranking.synthesize_iff`.

## Examples

With two counters, consider these two systems.

| System | First rule | Second rule |
| --- | --- | --- |
| Nested countdown | `drop, free` | `weak, drop` |
| Alternating resets | `drop, free` | `free, drop` |

The first accepts priority order `[0, 1]`. Reversing that order would
inspect a counter that can reset. The second admits the repeating
schedule `(1, 0) → (0, 1) → (1, 0)`. Requiring *some* strict decrease
at every step would accept both and be unsound.

An empty system passes even with zero counters. A single rule with
zero counters allows a self-loop.

## Scope

The decision theorem assumes the exact transition language above.
If these rules overapproximate program calls, a positive certificate
still works given a proof of coverage. Extra program guards may
block a repeating schedule. Failure of search then refutes the
abstract system's well-foundedness only. The checker does not infer
counters or coverage from arbitrary program syntax.

The algorithms here are executable Lean functions. No compilation
of the checker into the combinatory calculus is assumed.
