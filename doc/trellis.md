# A composition basis from finite tables

One family of finite tables, closed under composition, captures polynomial-time word functions at the algorithmic level.

Lean verifies the polynomial bound, a strict degree hierarchy, exact
Scott output in the combinatory calculus and a compiler for local rules
with sufficient blank space. The reduction from arbitrary polynomial-time
machines to such local rules is a paper argument below. A cost theorem
for the compiled combinators on a shared heap remains open.

## The entire basis

Each generator combines adjacent letters until the row is empty, emitting bits along the way.

Choose a finite set of states, two states for input bits, a right boundary
state, a binary operation on states and a fixed output word for each state.
Start with the encoded input followed by the boundary. Read every row
left to right, concatenating the output words. The next row contains the
products of consecutive pairs. For three input states `a,b,c` and boundary
`e`, with juxtaposition denoting the operation, the first rows are

```
a          b          c          e
     ab         bc         ce
         (ab)(bc)   (bc)(ce)
```

No associativity is required. This is the triangular evaluation of a
[trellis automaton](https://www.numdam.org/article/ITA_2004__38_1_69_0.pdf#page=4)
with output collected from every cell. Any nonempty composition of these
word functions is a program. There are no restrictions at the boundaries
between tables. The only binary operation on **programs** is composition.

## Exact worst-case degree

A composition of `k` tables has worst-case polynomial degree `2^k`, and this is sharp for every positive `k`.

An input of length `n` visits exactly `(n+1)(n+2)/2` cells. Each cell
emits a bounded number of bits because the table is finite. Charge one
unit per cell and per emitted bit, materializing each intermediate word
once. Two sequential row buffers and an output tape implement this
measure within a constant factor for each fixed table. Degrees multiply
under [composition](application-degree.md).

For sharpness, let bit states emit themselves, let the boundary emit
two zeros and send every pair to the boundary state. One pass appends
`2 + n(n+1)` zeros, squaring the shifted length `n+1` or more. Iterating
this example shows that even a different composition with fewer tables
cannot compute the same word function.

[Uses.bound](../Hstar/Trellis.lean) and
[hierarchy](../Hstar/Trellis/Hierarchy.lean) check both directions.
This also explains why an infinite supply of tables does not collapse
the hierarchy.

## Why finite polynomial closures fit

The cell states can live in a finite polynomial closure, and all local lookups can be affine.

Use fixed-width Boolean words for the states. A closure for words of
length at most `n` starts with the Boolean cast at depth zero and applies
`X ↦ Maybe (Bool × X)` successively `n` times. The empty Scott word is
the first Boolean selector. This proves inclusion of all the codes,
without asserting that they exhaust the closure. The general
[finite shape bound](../Hstar/FiniteShape.lean) supplies finite range.

[Table.affine](../Hstar/Trellis/Realization.lean) implements the
binary table by two affine lookups and the output table by one.
[Scott.rows_eq](../Hstar/Trellis/Scott.lean) implements the shrinking
traversal. The overlap between adjacent pairs lets each interior cell
contribute to two products. This is where the resource discipline
differs from ordinary affine application.

For example, a table reverses words by carrying letters unchanged
except at the right edge. When a letter meets the edge it becomes
the next edge, emitting that letter once. The initial edge is silent.
[reverse_separation](../Hstar/Trellis/Hierarchy.lean) proves that
reversal escapes the [affine lower bound](application-degree.md#a-limitation-of-extensive-operations)
even with all extensive operations available there.

## Why the family is complete on words

Two passes over adjacent pairs implement one simultaneous update from three neighboring cells.

Store pairs in a disjoint, silent copy of the alphabet. Two overlapping
pairs `(a,b)` and `(b,c)` reveal exactly the three arguments needed for
the next state at the middle site. Use any total rule on unused cases.
Each update loses one cell at each end. On the surviving interval the
result agrees with evolution on the infinite line, by induction on time.

The [padding theorem](../Hstar/Trellis/Padding.lean) supplies at least
`c(n+1)^k` zeros on both sides for any fixed natural numbers `c,k`.
Compose the growth table for right padding and use reversal to pad the
left. A preliminary table may encode each bit by a nonempty block and
append a fixed suffix, with all later rows silent.
[WithMargins.generates](../Hstar/Trellis/Local.lean) checks that any
local rule giving the requested output for all such margins compiles
to one fixed composition.

### From a tape machine to a local rule

A deterministic polynomial-time transducer has such a local rule because each transition only changes the head and its neighbors.

Use a single tape and emit at most one bit per transition. A machine
with several tapes can use tracks and a bounded number of sweeps per
simulated step. The visited interval grows by at most a constant per
step, so this costs polynomial time. An answer stored on tape can
be emitted by a final scan.

For a concrete framing, write each input bit `b` as `0 b 1 0` and
append `111`. Initialize the local evolution with the two raw bit
states. In one parallel update convert raw cells to tape letters,
placing the head at the unique center of three consecutive ones.
This also works on empty input. All future states belong to a disjoint
tape alphabet. The machine can skip the marker, scan blocks to the
left until a block of four zeros, and restore the original input in
polynomial time. The middle one of the marker fixes the alignment.
The external zeros are blank tape.

A tape letter can also carry the head state. Neighboring letters
determine the new letter and any incoming head. Only a headed letter
emits, according to the transition about to be taken. After halting
all emissions are empty and the configuration is stationary.
If the whole computation takes at most `T` steps including setup,
blank margins of `2T+2` suffice. The head can move at most `T` sites,
and at most `T` sites disappear from each end before it halts.
Thereafter the shrinking interval can only discard silent cells.
A polynomial majorant for the margin gives the parameters of
`WithMargins.generates`. No runtime clock or interpreter is needed.

## Verification boundary

The Lean results give a word algorithm and a denotational witness for each composition.

In the calculus generated by substitution S, erasure K and join J
(SKJ), `Built.realizes` proves existence of a finite term with the
specified Scott output on every Boolean word. Its construction uses
chosen representatives of behaviors. The cell cost applies to the
row algorithm. It does not bound evaluation of every representative,
or imply termination on arbitrary affine arguments. Unrestricted
application of the SKJ witnesses is outside this result.

## Review

These commands check the hierarchy, local simulation, realization and pinned theorem statements.

```sh
lake build Hstar.Trellis.Hierarchy Hstar.Trellis.Local
lake test
```
