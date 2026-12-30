# Fourteen small replays for annihilator arithmetic

Each replay has a **checked starting database**, a sequence of clause
instances, and a final fact. [WorkReplay](../Hstar/Oracle/WorkReplay.lean)
checks every premise against the preceding facts. `Replay.Test.replay`
proves derivability with just the selected families and seeds.
`Replay.Test.sound` certifies the answer. Both use the actual clauses
in [the menu](../Hstar/Oracle/WorkMenu.lean).

## Reading the cases

Row indices here start at zero within each block. Every expression
in a row includes its subterms. A displayed application such as
`M x` needs its result class and the application edge. The name
`M` itself denotes a closed program. For a replay on a fixed set of
classes, record which needed values, edges and premises are available,
which can be materialized, and which goal is already present without
the selected blocks. A proof may work by another route. The lists
below describe particular routes and make no minimality claim.

Use `I` for identity, `BOT,TOP` for the least and greatest programs,
`Y` for least fixed point, `K x` for the constant returning `x`,
`S f g x = f x (g x)`, `f[g]` for composition and `≤,≰` for
order and failure of order. A leading N on a predicate marks explicit
negative evidence. See [working logic](working-logic.md) for sequent
expansions and [observer fusion](observer-fusion.md) for restrictions.

## Recursion

[WorkReplayCallback](../Hstar/Oracle/WorkReplayCallback.lean) compares
two seed-free paths to one equation. Let `C` be the callback restriction,
`q = S I` and `c = C[q]`. The shared goal is `Y c = C (Y[I])`.

* `directCallback` uses `callbacks[3]` at `I`.
* `expandedCallback` uses `callbacks[1]` to get `c[C] = c`,
  `transport[2]` to get `Y c = C (Y q)` and `transport[3]` to get
  `Y q = Y[I]`. Apply `C` to the latter equation and use transitivity.
  This route also mentions `c[C]`, `Y q` and `C (Y q)`. The last value
  may already be represented by either side of the shared goal.

`guardedFailure` starts with `Strict I`. Let `DIV` detect nonzero
inputs, `J` denote join, `B` composition, `M = J[B DIV]` and
`g = (M I)[B C]`. Then `live[0]` gives `NUnique C`,
`conditional[2]` gives `NUnique g`, and `notUnique[2]` gives
`TOP ≰ Y g`. The intermediate programs are `C, M I, B C, g, Y g`.
Here `Unique` means having only one fixed point.

## Signed exchange

[WorkReplayMasks](../Hstar/Oracle/WorkReplayMasks.lean) tests three
paths from ordinary facts to ordinary facts. Write `Z f = eq(f,BOT)`
for the zero test. Each sequent, positive or refuted, uses a single
pointwise pair of tests.

| Replay | Seed | Intermediate facts | Goal | Rows |
| --- | --- | --- | --- | --- |
| `positiveMask` | `Strict DIV` | `Z I ⊢ Z DIV` | `M DIV ≤ M I` | `strict[1], maskOrder[0]` |
| `negativeMask` | `I ≰ DIV[BOT]` | `Bad(Z BOT,Z I)` | `M I ≰ M BOT` | `nonzero[1], maskFail[0]` |
| `collapseMask` | `NStrict (K I)` | `Unique m, Closure m` | `m = TOP` | `maskUnique[1], mask[0], notUnique[14]` |

In the last row `m = M (K I)`. Only this program needs both extra
facts. In the middle row `Bad` refutes an implication. It does not
assert uniform failure at every environment.

[WorkReplayNative](../Hstar/Oracle/WorkReplayNative.lean) holds the
starting facts and goals fixed in two further replays. Both use
[ordinary program rules](support-laws.md).

* `nativeFailure` takes `negativeMask` directly through `compare[3]`.
  The two tests and their proof pair drop out.
* `nativeCollapse` takes `collapseMask` directly through `signs[1]`.
  No intermediate tag is needed, and the program terms are unchanged.

## Boolean coordinates

[WorkReplayCenter](../Hstar/Oracle/WorkReplayCenter.lean) uses the
same program `p = putR I` twice. Set `q = readR p`, let `a` be the
coordinate-zero atom and let `F` be [canonicalization](center-closure.md).
Both start with `p ≤ I`.

* `emptyBit` also uses `p I ≤ BOT`. Then `access[2]` gives `a ≰ F p`.
* `fullBit` instead uses `q I ≰ BOT`. Rule `access[4]` gives
  `q ≤ I` and `access[0]` gives `a ≤ F q`. This route does not
  need `F p`, a complement witness, or an implication.

## Comprehension

[WorkReplayRequest](../Hstar/Oracle/WorkReplayRequest.lean) uses
the [sixteen direct clauses](direct-formation.md), at indices 1 and 14
(rows 2 and 15 in that document). Both replays start empty and
form `z = eq(I,BOT)`. The only intermediate fact is `Form z`.

* `named` ends at `Proof(Request z)`. The additional application
  is the whole conclusion. Its constant has a [finite definition](named-keys.md).
* `expanded` ends at the fully expanded comprehension sequent on `z`.
  It uses the query, its negation, the proposed name and the two
  agreement implications inside a rejected counterexample.

`Replay.sameRequest` proves that either goal implies the other in the
presence of the background. This is an unbounded deduction. In a
finite run test separately whether the short proof key can be consumed
by another rule. Merely recording more requests is a weak outcome.

The final two replays follow a comprehension fact into the algebra
using [exports](form-outputs.md). With the same `z` as above,
`exportKey` uses `forms[2], requests[0], exports[2]` to get
`Y[Request z] = BOT`. In `exportCover` replace the middle step
by `collect[0]` to get `Y[Hit (Spec z)] = BOT`, using the
[factored request](existential-keys.md). `Replay.sameExport`
checks conversion in the background. These are integration tests.
Count their keys separately from conclusions about programs outside
the logical vocabulary.

```sh
lake build Hstar.Oracle.WorkReplayNative Hstar.Oracle.WorkReplayCallback Hstar.Oracle.WorkReplayCenter \
  Hstar.Oracle.WorkReplayRequest Hstar.Oracle.WorkReplayMasks
lake env leanchecker Hstar.Oracle.WorkReplay Hstar.Oracle.WorkReplayRequest
```
