# Full reflection with unary relations

The newer [guarded presentation](guarded-arithmetic.md) keeps the
same clause count, uses local decoding and derives case analysis.
This note describes the earlier presentation and its encoding choices.

**Two unary predicates and twenty positive Horn clauses** suffice to
translate every derivation of the reference system for full
second-order arithmetic, including open derivations. The programs use
ordinary application and closed terms. Any extra names for closed
programs can be nullary functions. This presentation requires no new
binary relation or binary function. It assumes the existing application
graph, congruence and [program equations](conversion-audit.md).

The predicates are `Grid` for rank calculations and `Judgment` for
entailments. A separate unary `Known` predicate is optional. It allows
many theorems to occupy just their query key. For zero-set consequences
one can often use the ambient program order directly.

## The two predicates

The [four rank clauses](../Hstar/Oracle/UnaryGrid.lean) and
[sixteen inference clauses](../Hstar/Oracle/UnaryProof.lean) use only
one program argument per fact. The following substitution in the
[twenty-clause description](twenty-clauses.md) gives the complete
unary list. Write `put x y` for a program assembled from two inputs.

* Replace every occurrence of rank alignment on programs `x,y` by
  `Grid (put x y)`.
* Replace every occurrence of entailment on keys `x,y` by
  `Judgment (put x y)`. In particular transitivity is the clause

```
Judgment (put x y), Judgment (put y z) => Judgment (put x z)
```

Each occurrence of `put` expands inline, including those in the heads.
Likewise all auxiliary names for conditions in the Lean statements
expand to conjunctions of positive premises with shared variables.
A witness in a premise is just a rule variable. No binary relation
is computed on the side. In particular a transitive consequence needs
its own existing head program in the bounded search.

The Lean theorems below are relative to
`Hstar.Observation.Completion.Reflection.Board.Unary`.
`Faithful` means that equal encodings have equal corresponding fields.
For every faithful encoding and valid alphabet, `fact_iff` identifies
the derivable packed judgments exactly with the original
[27-clause presentation](binary-reflection.md).
`Judgment.unpack` also checks that arbitrary derivable inputs really
encode proofs. `consistent` excludes the judgment from truth to
contradiction. These are unbounded proof translations. They do not
require an injection of the square of a finite carrier into itself.
An enumerated application graph is partial.

## Choosing an encoding

Two implementations have checked projection laws.

* **Pointwise** uses `S (B PAIR x) y`, where `S f g t = f t (g t)`,
  `B f g t = f (g t)` and `PAIR` is the closed pairing program.
  The original conversions already recover both fields. The theorem
  `unary_full` works at any valid alphabet.
* **Curried** uses `PAIR x y`. Add
  `hd (PAIR x y) = x` and `tl (PAIR x y) = y` for first and second
  projections. [paired_valid](../Hstar/Oracle/UnaryPair.lean) checks
  these two equations in the completion. `paired_full` and `paired_iff`
  give the translation and exact comparison at the selected tree spine.
  Adding the equations can also change the underlying program
  congruence. Each exact comparison uses the same alphabet on both sides.

Neither encoding evades the space cost of representing a relation.
If there are a million distinct endpoint pairs to remember, faithfulness
requires a million different packed programs for those judgments. A
unary bit on each of 65,536 classes cannot store all those distinct
pairs. This makes the choice of conclusions to materialize important.

## Avoiding packed conclusions

Two kinds of consequence can use a smaller representation.

**Order.** Let `BOT` be the least program, `DIV` the test taking
`BOT` to itself and every other input to the greatest behavior, and
`Zero(f)` the equation that `f` applied to the environment gives
`BOT`. Write `+` for join and `f <= g` for `f + g = g`. Whenever

```
g <= B DIV f
```

is already known, it certifies the implication from `Zero(f)` to
`Zero(g)`. This can be answered on demand, or materialized by one
extra unary clause when the packed program is present. In addition to
the usual join laws, the proof uses

```
B (x + y) t = B x t + B y t
B DIV BOT = BOT
```

The first equation is pointwise join in **function** position.
No preservation of joins in an arbitrary argument is assumed.
[Logic.zero](../Hstar/Oracle/SequentOrder.lean) transports a comparison
through equality substitution. [zero_proof](../Hstar/Oracle/UnaryZeros.lean)
applies it to the finite calculus and `ordered_valid` checks both
conversions. `zeros` and `paired_zeros` derive the packed conclusions
in the two encodings. This shortcut is admissible with these conversions.
No converse completeness of the finite order test is assumed.

**Theorems.** Write `unit` for the truth key. The
[six optional clauses](../Hstar/Oracle/UnaryKnown.lean) give a third
unary predicate, with `known_iff` proving exactly

```
Known x  iff  Judgment (put unit x)
```

in the unbounded calculus. One rule imports the right side, another
applies a proved implication. Four direct rules handle identity,
substitution of an environment, conjunction and existence of agreement
witnesses. In particular the last rule can mark the negation of
universal rejection directly using only the rank premises for
[agreement](existence-facts.md). No witness is chosen by a program.

**Fixed ranks.** [specialize](../Hstar/Oracle/UnarySpecialize.lean)
derives a version of this last clause at any chosen rank. At each
fixed natural number `n`, expand `instanceKey a n x` for alphabet
`a` into a program pattern with just the body variable `x`. Its
conclusion `Known (instanceKey a n x)` needs no premises. This
specializes the *input* query rank. The existence assertion itself
still has a higher rank. A finite selection of these shortcuts leaves
the general comprehension rule in the core.

## Finite experiments

**These are fixed-node experiments.** The class count measures the
quotient of a selected, subterm-closed pool. Only applications
already represented in the pool modulo congruence can be used.
No rule fills missing application nodes between existing classes.
A search that saturates those nodes as well has a different fixed
point, even at the same class count. These results cannot predict
its proof yield, memory demand or runtime. The large mixed run
started with 258,251 syntax nodes including three atoms, so its
application table has at most 258,248 entries.

The [unary engine](../scripts/reflection/unary.py) creates just two
unary fact tables in addition to the existing application graph.
The optional [theorem experiment](../scripts/reflection/known.py)
adds a third. All terms in each clause must exist modulo equality,
including every packed conclusion. The rules supply no goal edges.
These are structured pools with candidate terms supplied deliberately,
using the [search protocol](reflection-search.md). The scripts are
experimental Python implementations outside the Lean proof.

The mixed pool interleaves the earlier workload with packed candidate
keys and all rank rows through level nine. At each budget the two
numbers in the score columns compare the core and the core with
the single derived order clause on the **same graph**. Goals are
distinct nonmerged pairs whose packed key is present.

| Classes | Encoding | Judgment facts | All goals | Arithmetic and sets |
|---:|---|---:|---:|---:|
| 4,096 | Pointwise | 81 / 81 | 80 / 80 of 246 | 15 / 15 of 146 |
| 4,096 | Curried | 93 / 93 | 92 / 92 of 264 | 15 / 15 of 146 |
| 16,384 | Pointwise | 163 / 241 | 98 / 146 of 183 | 29 / 77 of 77 |
| 16,384 | Curried | 165 / 277 | 98 / 146 of 183 | 29 / 77 of 77 |
| 65,536 | Curried | 195 / 1,170 | 98 / 146 of 183 | 29 / 77 of 77 |

As the graph grows, new equations merge previously distinct goals.
Do not compare fractions across rows as if the goals had stayed fixed.
The larger run exposes the order comparisons needed for the shortcut.
The 48 additional domain goals are all zero-set implications.
The 65,536-class graph needed 258,251 distinct input terms. Its 975
extra facts came directly from the order shortcut. Transitivity
added none. This pool supplies few chains of packed keys. Its score
does not estimate general deductive coverage or the number of proofs.

On the witness probes, 4,096 classes supported 27 ordinary collection
goals using curried packed proof terms. Omitting that proof scaffolding
and supplying the bare query keys instead supported 51 using `Known`.
The latter graph had **none** of their packed truth implications.
At 8,192 and 65,536 classes both routes recovered all 61 distinct
ordinary collection goals. A third enumeration supplies the bare query
keys without the rank table, using the fixed rule for rank-zero input
queries. It recovered 28 ordinary collection goals at 2,048 classes
and all 61 at 4,096. The other two probe families, tight agreement
and strict complementation, received no proofs from this rule.
The enumeration and rule set both change in this comparison.

A separate [order-only run](../scripts/reflection/order_queries.py)
asks 112 zero-set questions about arithmetic and finite sets.
At 512 classes, supplying only comparison terms allowed 84 positive
answers with zero packed keys. Interleaving each comparison with its
packed conclusion left room for 46 distinct questions and gave 44
positive answers. At 2,048 classes both orders gave 84. These are
direct equality lookups, with no reflection facts assumed or stored.

A control at 4,096 classes used the original mixed order with no new
terms for the unary rules. Neither encoding produced a single grid
or judgment fact. **No packed goal keys were present.** Direct
comparison still certified 23 of the 32 distinct zero-set questions
whose two programs were available in that same graph. This is a
reason to keep direct access to the algebra and to evaluate changes
to enumeration independently of changes to rules.

## Review

Run at the repository root after building the project. The tests
include the arity of every predicate occurrence in the core and in
the optional theorem rules. The earlier binary engines serve as
reference experiments only.

```sh
lake build Hstar.Oracle.UnaryKnown
lake env leanchecker Hstar.Oracle.UnaryKnown
export REFLECTION_BASIS=$(mktemp)
lake env lean --run scripts/reflection/export.lean > "$REFLECTION_BASIS"
python3 scripts/reflection/test_saturate.py
python3 scripts/reflection/unary.py "$REFLECTION_BASIS" --budget 4096 16384
python3 scripts/reflection/unary.py "$REFLECTION_BASIS" --budget 65536 --put curried
python3 scripts/reflection/unary.py "$REFLECTION_BASIS" --order probes --budget 65536 --put curried
python3 scripts/reflection/known.py "$REFLECTION_BASIS" --budget 2048 4096 8192 65536
python3 scripts/reflection/order_queries.py "$REFLECTION_BASIS"
python3 scripts/reflection/order_queries.py "$REFLECTION_BASIS" --plain --budget 4096
python3 scripts/reflection/unary.py "$REFLECTION_BASIS" --order plain --budget 4096
```
