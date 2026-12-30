# Finite search over reflection rules

At 65,536 program classes, [order shortcuts](compact-totality.md)
raised the number of distinct arithmetic and insertion-set sequents
proved from **29 to 77 out of 77** in a structured enumeration.
All 77 survived disabling higher ranks. A different workload,
asking for existence of witnesses, separated two
[provably equivalent](existence-facts.md) versions of comprehension.
The experiments favor keeping order rules and giving existence a
fixed conclusion. They do not estimate the number of all small proofs.

## Protocol

The experiment freezes **nodes as well as classes**. A missing
application with two existing arguments and an existing result
cannot be added by an equation. This is a stricter restriction
than keeping only the classes fixed while saturating all possible
nodes connecting them. The two searches need not agree on equality,
available proofs or cost.

Each comparison freezes the program graph before running any Horn
clauses. [Lean](../scripts/reflection/export.lean) exports closed
application trees over substitution `S`, constant `K`, and join `J`
with common subterms shared. The data presentation is the tree spine
with identity leaf label and `K` branch label. The
[builder](../scripts/reflection/calculus.py) checks sixteen reference
outputs against the exported syntax, including both agreement tests,
a complemented query, and the compiled addition goal.

The [graph](../scripts/reflection/saturate.py) identifies terms by
congruence and instances of the [eighteen conversions](conversion-audit.md).
By default it also uses thirteen
[extra equations](../Hstar/Oracle/SearchEquations.lean) for join,
the test `DIV` of non-bottom behavior, and the membership scan.
`Experiment.sound` checks these equations on all term arguments,
`Experiment.valid` checks the resulting alphabet, and
`Experiment.consistent` excludes derivation of contradiction in its
finite sequent calculus. Names are relative to
`Hstar.Observation.Completion.Reflection`.

Both sides of a conversion and **every application** in a rule,
including the head, must already be available modulo congruence.
For example, a pullback needs both composed endpoints. The search
never allocates programs by inference. After each expansion of the
subterm-closed prefix, the graph recomputes equality to a fixed point,
then issues as many further terms as the deficit in classes until the
requested size is reached. Each additional subterm can add at most
one class. The default mixed order needed 257,363 distinct terms
for 65,536 classes.

Horn inference starts with no assumed entailments. The reference
engine evaluates conjunctive queries and closes transitivity. The
faster engine maintains predecessor and successor bit sets, indexes
pullbacks by their shared argument, and computes pairing by intersection
of predecessor sets. For a new edge from `i` to `j`, every new path
connects a predecessor of `i` to a successor of `j`. The
[tests](../scripts/reflection/test_saturate.py) compare all facts of
both engines on small graphs. Both use the same pattern compiler.
The Python transcription and execution are outside the Lean proof.

## Mixed arithmetic and insertion sets

The [mixed order](../scripts/reflection/workloads.py) supplies rank
operations through level nine, arithmetic operations, membership
scans on small insertion trees, equality and order contexts, then
pairs of sampled operators. This deliberately supplies relevant
subterms, including goal keys. No goal **edges** enter saturation.

| Rules at 65,536 classes | Keys | Entailments | Filtered | Domain / 77 | All goals / 183 |
|---|---:|---:|---:|---:|---:|
| 27 original | 8,971 | 879,176 | 349,945 | 29 | 98 |
| 28 [tight agreement](agreement-rank.md) | 8,971 | 879,244 | 350,013 | 29 | 132 |
| 31 order shortcuts | 8,971 | 936,503 | 407,272 | 77 | 149 |
| 32 plus [strict complements](complement-masks.md) | 8,971 | 936,503 | 407,272 | 77 | 149 |
| 32-zero restricted to rank zero | 7,118 | 700,258 | 280,354 | 77 | 79 |

A key pairs a recognized rank with a query body. An entailment is
an ordered pair of key classes, counted once regardless of proof
multiplicity. Filtered counts omit the diagonal and conclusions
already of the form `eq(x,x)`. Many easy consequences still remain.
Goal counts deduplicate pairs, excluding missing endpoints and pairs
already equal by conversion. The same 183 pairs were present by
16,384 classes, with the same goal scores. At 4,096 classes, 27
and 31 proved 52 and 74 of 91 present goals respectively.

The domain families cover addition and multiplication at zero,
constructor closure, preservation of zero sets under `DIV`, duplicate
insertion and the implications from a scan to its head and tail.
The scan implications and zero-set tests directly favor the order
rules. For example, before deduplication 31 recovered all 80
zero-set tests where 27 recovered none. Both proved all 16 arithmetic
base equations and all 16 duplicate insertions. The wider score
includes direct tests of projection, double negation, totality and
the bridge from tight to original agreement. All 34 new goals of
the 28-clause version came from that last bridge.

The rank-zero restriction keeps only the base level, reflexivity,
transitivity, pullback, equality identity, seed and successor,
short totality, its weakening, zero-set consequence and complement
discharge. It cannot support the full translation. For 32, the
complement clause had 98,826 possible instantiations after matching
existing terms and level constraints. Of these, 18,564 satisfied
the entailment premise at saturation. It contributed no new facts.
Ranked discharge likewise added none. Neither fixed-conclusion
variant changed scores here.

## Controls

The choice of equations and enumeration order matters.
With only the eighteen conversions, 65,536 classes represent 105,475
terms. Both 27 and 31 prove 16 of 102 present domain goals. The
wider scores are 109 and 110 of 244. The sets of goals differ from
the default run, since equality affects both merging and how far the
enumerator gets. Raw fact counts even increase with fewer equations.

In literal order by leaf count over `S,K,J`, the same class budget
gives no recognized keys. Interleaving each literal body with its
rank-zero key and zero-test key gives 21,841 recognized keys, with
only reflexive entailments for 27 and 31. The restricted equation
basis is not a complete combinator evaluator. None of these orders
models a production system's learned weights or its full equality
theory.

## Witness probes

A dedicated enumeration exposes the terms needed for existential
introduction. For test `a`, the goal is
`unit |- ~reject(a)`, meaning that some witness passes. The graph
contains its challenge, conjunction with the pulled-back truth
query and the intermediate programs for simplifying the pulled-back
contradiction. It includes the original discharge premises' endpoint
terms as well. This probes one particular proof route. It does not
supply all intermediate terms of the reverse translation.

| Variant | 4,096 classes / 88 | 16,384 classes / 102 |
|---|---:|---:|
| Original 27, 28, 31 or 32 | 0 | 0 |
| 27-fact, assert ordinary agreement existence | 29 | 34 |
| 32-fact, assert strict complement existence | 30 | 34 |

At the larger size the goals divide equally among ordinary agreement,
tight agreement and strict complements. Each successful variant proves
exactly its own family. The change to 27 preserves every unbounded
derivation in both directions. Its increased bounded yield thus
comes from the route through existing terms.

## Reproduction

Run from the repository root using Python 3.10 or later and the
project Lean toolchain. Each benchmark emits one line of JSON
(JavaScript Object Notation) per graph and per saturation run.
The per-rule gains include any transitive consequences of the new
edge and depend on scheduling.

```sh
lake build Hstar.Oracle.SearchEquations Hstar.Oracle.BoardSolvable Hstar.Oracle.BoardTight
export REFLECTION_BASIS=$(mktemp)
lake env lean --run scripts/reflection/export.lean > "$REFLECTION_BASIS"
python3 scripts/reflection/test_saturate.py
python3 scripts/reflection/bench.py "$REFLECTION_BASIS" --budget 4096 16384 65536
python3 scripts/reflection/bench.py "$REFLECTION_BASIS" --order probes --budget 4096 16384
python3 scripts/reflection/bench.py "$REFLECTION_BASIS" --bare --budget 65536 --versions 27 31
python3 scripts/reflection/bench.py "$REFLECTION_BASIS" --order literal --budget 65536
python3 scripts/reflection/bench.py "$REFLECTION_BASIS" --order keys --budget 65536
```
