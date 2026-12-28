# Discharging Horn premises by Scott order

A single Scott closure can hold facts, implications, and partially applied
implications. The same two-variable inference consumes one premise at a
time. The proof works on arbitrary completed values. The arithmetic example
still uses numerical addresses and a join over local rule instances.

## One rule

Fix a generator `g` and a seed `b`. Write juxtaposition for application,
`≤` for Scott order, `⊔` for join, `BOT` for the least element, `I` for
identity and `K b` for the constant function with value `b`. The operation
`V g` sends an input to the least element above it closed under `g`. Define

```text
D        = V (g ⊔ K b)
T        = D BOT
gate x f = λt. t x (f t)
```

The assertion `f ≤ D` means that for every table `t` containing the seed
and closed under the generator, `f t ≤ t` (theorem `seeded_iff`). The least
such table is `T = V g b` (`theory_bot`). If it answers an observation
at address `x` with at least identity, every such table does too.

```text
I ≤ T x      gate x f ≤ D
-------------------------
          f ≤ D
```

Indeed, `f t ≤ t x (f t) ≤ t`. Theorem `discharge` needs no assumption
about how the address is represented, and no test for a negative answer.
It also works when the answer is the greatest element.

The Galois connection `K a ≤ D ↔ a ≤ D BOT` (`const_le_iff`) identifies
constant conclusions with facts. For example, start with
`gate x (gate y (K a)) ≤ D`. Observing `x` leaves the reusable implication
`gate y (K a) ≤ D`. Observing `y` then gives `K a ≤ D`, hence `a ≤ T`.
The two-variable count fixes the theory. Quantifying over the closure as
well would require a third variable.

## Exactness and arithmetic

For a numerical address `n`, the row at `n` is the equality test against
the Scott numeral for `n`. On numerals it gives identity on a hit and
bottom on a miss. Each edge with two inputs and one output contributes
a nested gate ending in the constant output row. The generator is the join
of these operations. Both tests see the same table.

The finite proofs give a closed table by joining their rows. Leastness
bounds the generated table by this table, while induction on finite proofs
gives the reverse bound (`hull_eq`). Thus even an infinite family of clauses
creates no extra rows at the limit. Theorem `Proof.discharge_le` performs
the forward induction by two discharges per edge. Theorem `fact_iff`
recovers finite provability from the resulting inequality.

In `HornArithmetic`, `Cut.Local` lists the one-step typing and sequent
rules of the cut calculus. A distinguished seed fills unused premises.
The constructor for binding is syntax here. No function evaluating
an arbitrary semantic zero test is assumed. Theorem `Cut.arithmetic_iff`
identifies the generated rows exactly with derivable judgments.
`Power.hornProof` translates full second-order arithmetic derivations
to finite Horn proofs. Theorems `Power.query_le` and `Power.query_sound`
give the resulting order comparison and its soundness for sentences.
These are about derivability and soundness, with no claim of completeness
for arithmetic truth.

## What remains to compile

The only infinite join needed to specify the arithmetic generator is over
individual rule instances. Theorem `stream_generator` realizes this join
in pure combinatory logic with join, given a program enumerating packed
edges. The program is required to be total and its range must be exactly
the desired edges. The arithmetic instance of that hypothesis remains open
in the formalization.

A construction on paper is to enumerate finite tuples of a constructor
index, a context, bits, numbers and raw syntax trees by increasing total
size. Instantiate the chosen constructor, replacing malformed tuples and
failed context lookups by a fixed reflexivity instance. Renaming and
substitution terminate by structural recursion. This lists every local
instance without deciding provability. For a syntactic implementation,
unfold a stream from index zero by joining the current gate with the
remaining stream. Each particular gate then has a finite order derivation
by following the stream to its index. Proving this inside a finite
equational proof system is separate from proving equality of denotations.

This construction offers no small-term guarantee. Pairing nested syntax
into a single number can make even the address of an elementary judgment
expensive. The gate rule is independent of this choice. Structured
addresses with direct tests on their constructors are a natural alternative.

## Review

Run the following commands from the repository root.

```sh
lake build Hstar.Oracle.HornDischarge Hstar.Oracle.HornProgram
lake env leanchecker Hstar.Oracle.HornClosure Hstar.Oracle.HornArithmetic Hstar.Oracle.HornDischarge Hstar.Oracle.HornProgram
lake test
```
