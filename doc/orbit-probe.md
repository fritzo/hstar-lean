# Measuring access to guarded comparisons

Writing a guarded application directly as a composition exposed more proved
comparisons in both frozen graphs. The largest gap was 387 versus 18. This
measures lookup coverage within each graph. It gives no runtime comparison
and no causal comparison between the two theories.

## Experiment

[The probe](../scripts/orbit_probe.py) only needs a simplifier and a collection
of stored representatives. It never inserts a query. For an existing read-only
reader named `db`, run the following with the repository on the Python path.

```python
from scripts.orbit_probe import probe
for spelling, counts in probe(db.simplify, db.terms).items():
    print(spelling, dict(counts))
```

The simplifier accepts prefix expressions. It returns a canonical string for
stored terms and simplifies known subexpressions of missing terms. A comparison
`LESS x y` returns `I` for proved, `BOT` for refuted and an unresolved expression
otherwise. A class is an equivalence class of represented programs.

The vocabulary comprises identity `I`, the first and second selectors `K` and
`F`, composition `B`, exchange `C`, substitution `S`, join `J`, the least and
greatest elements `BOT` and `TOP`, boxing `CI = C I`, right injection `INR`,
pairing `PAIR`, the type constructor `A`, universal closure `V`, the test cast
`SEMI` and the definedness cast `DIV`. Each expression uses ordinary application
`APP f x = f x`, composition `COMP f g = B f g` and exchange `TRAN f x = C f x`.

The two input manifests are identified by their 256-bit Secure Hash Algorithm
(SHA-256) digests. Both were inspected in release mode.

| Snapshot | Classes | Manifest digest |
|---|---:|---|
| SKJA, the substitution, constant, join and type-constructor theory | 16,576 | `318b24901a6b560b7e52c8bf323598aed2b0d227e06b3f666d0f23a7fa5ff71d` |
| Z2, the shallow second-order arithmetic extension | 16,383 | `eea8e55b968ce0a6273cec12b51c614f30fd7fecbecf45f7cd36cec2a6aa89eb` |

## Which enumerations exist?

About two fifths of the seed and constructor pairs had a represented
enumeration, with considerable sharing. Write `z` for the seed, `s` for
the step, `h = C B s` for precomposition by the step and `E` for the
enumerator returning the join of callback results along the orbit.

| Spelling of E | SKJA pairs out of 256 | Z2 pairs out of 256 |
|---|---:|---:|
| Compose, `B (CI z) (V h)` | 110 | 95 |
| Transpose, `C (V h) z` | 110 | 95 |
| Iterate boxes, `V (C B h) (CI z)` | 92 | 64 |
| Any of the three | 110 | 95 |
| Distinct classes in the union | 20 | 17 |

[OrbitLaws](../Hstar/Oracle/OrbitLaws.lean) proves the equalities in
`Generation.orbit_transpose` and `Generation.orbit_iterate`. For every
represented pair, all three inequalities `CI z ≤ E`, `CI (s z) ≤ E` and
`B E h ≤ E` were proved. Many are identities after merging. For example,
the last comparison had unequal representatives only 23 and 16 times
respectively. No spelling found the particular pair `K, INR` in either
snapshot. Seeding this enumeration would be a separate experiment.

## Which comparisons exist?

Direct composition covered every represented application of the factored
form and many more. For each distinct enumeration and each program `f` in
the vocabulary, compare `APP (COMP (APP B E) CS) f` with `COMP E (TRAN S f)`,
where `CS = C S`. Parentheses here mark subexpressions. Both send a selector
`p` to `E (S p f)` by `Generation.guard_comp` and `Generation.guard_at`.
The guard operator itself occurred for only 5 of 20 and 1 of 17 enumerations.

For each enumeration compare every ordered pair of guarded programs `f,g`
excluding identical symbols, `f = BOT` and `g = TOP`. This gives 211 queries
per enumeration. A comparison counts only if both operands are stored.
The final column counts proved comparisons with distinct guarded operands
where the unguarded comparison was not proved. The query set was chosen
during exploration, so use new held-out programs before tuning weights.

| Graph and spelling | Applications | Comparisons represented | Proved | Refuted | Local proofs |
|---|---:|---:|---:|---:|---:|
| SKJA factored | 66/320 | 691/4,220 | 314 | 377 | 80 |
| SKJA direct | 158/320 | 1,238/4,220 | 536 | 702 | 152 |
| Z2 factored | 10/272 | 73/3,587 | 18 | 55 | 5 |
| Z2 direct | 109/272 | 775/3,587 | 387 | 388 | 91 |

Every represented comparison was decided. The counts refer to syntactic
queries, so two queries can reach the same stored fact. The guard expressions
are equal for every enumeration, including ones with redundant points.
Interpreting their order as exact pointwise comparison requires a separate
hypothesis such as `Generation.Selectable`. The probe assumes no such
hypothesis about arbitrary seed and step pairs.

## Can the graphs already recognize a datatype?

Both graphs recognize ten candidate constructor pairs with a small decoder.
None has a stored enumerator under the three spellings above. This separates
two costs of using a conditional rule, finding its premises and constructing
the terms in its conclusion.

For seed `z`, step `s` and decoder `k`, require that `APP k z` simplifies
to `K` and `COMP k s` to `INR`. First collect steps per decoder, then scan
the seeds only for successful decoders. Small ranges over the 16 symbols
above. All ranges over stored representatives. Each cell counts triples,
distinct syntactic pairs `(z,s)`, and triples with an available enumerator,
in that order.

| Decoders | Seeds and steps | SKJA | Z2 |
|---|---|---:|---:|
| Small | Small | 1 / 1 / 0 | 1 / 1 / 0 |
| Small | All | 10 / 10 / 0 | 10 / 10 / 0 |
| All | Small | 36 / 5 / 0 | 33 / 6 / 0 |

The small solution is `(K, INR, I)`. Enlarging the constructor vocabulary
found `(ARROW K, ARROW ∘ INR, A)` in both graphs. Here `ARROW` builds
function spaces and `∘` denotes composition. The [Lean proof](../Hstar/Oracle/ArrowData.lean)
establishes this candidate independently of the graphs. Other matches
remain candidates. A miss can also reflect incomplete simplification.

```python
from scripts.orbit_probe import case_probe
for key, (found, present) in case_probe(db.simplify, db.terms).items():
    print(key, len(found), len({(z, s) for z, s, k in found}), len(present))
```
