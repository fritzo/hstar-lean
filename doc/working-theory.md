# Annihilator arithmetic for finite saturation

Start with the **twelve-clause reference** as a control and the
**sixteen direct clauses with three named keys** as a working candidate.
The first comparison asks whether ordinary substitution, separate
formation and smaller patterns pay for their extra rules and constants.
Run the [fourteen replays](working-replays.md) to diagnose missing
intermediates. Judge productivity on independent ordinary programs.
See [compact equations](working-equations.md) for shorter key definitions,
redundant signed rows and unconditional laws for abstraction.

## What is certified

[Work.guarantee](../Hstar/Oracle/WorkPortfolio.lean) proves a lower
bound of [full second-order arithmetic](source-arithmetic.md) for
each foundation below with **any selection** of the checked blocks.
Every source proof with no undischarged assumptions gives a finite
deduction of the translated goal. Any deduction of that goal implies
truth at every assignment. The translation gives no bound on how many
intermediate programs a finite saturation must include.

Each checked Horn clause preserves truth in the completed observation
model for every substitution by finite program terms. This is the
quantifier in `Work.Certified`. For the distinction from quantifying
over arbitrary completed arguments, see [native validity](native-validity.md). This permits interleaving learned
equations, signed facts and logical steps. Some shortcuts also have
[forward derivations](admissible-bridges.md) in the reference system.
Others use properties of the model. Arbitrary added conjectures do
not inherit the guarantee without a soundness proof.

The reference transfer `FoldPair.vanish_of_algebra` and the direct
transfer `Realize.direct` use the [audited background](background-laws.md).
The latter does not need equality reflection for the translation.
Keep it for discovery. The native order bridges have their own model
proofs. Nothing here requires a new binary relation, a new function
of positive arity, an arithmetic primitive or a uniform choice program.

## Read the exact clauses

[The exporter](../scripts/working_rules.lean) generates three readable
Lean files. Check each file after generation. These checks compare
every printed rule with its definition under **arbitrary** program
substitutions. A display mistake can therefore fail the check even
when the original mathematics is correct.

```sh
set -e
lake build Hstar.Oracle.WorkPortfolio Hstar.Oracle.WorkReplayNative \
  Hstar.Oracle.WorkReplayCallback Hstar.Oracle.WorkReplayCenter Hstar.Oracle.WorkReplayRequest
out=$(mktemp -d)
lake env lean --run scripts/working_rules.lean > "$out/rules.lean"
lake env lean --run scripts/working_rules.lean definitions > "$out/definitions.lean"
lake env lean --run scripts/working_rules.lean traces > "$out/traces.lean"
for file in "$out"/*.lean
do
  lake env lean "$file"
done
echo "$out"
```

* `rules.lean` gives each row as a list of inputs and one output.
  The two variables are `_x0, _x1`. Only the background has a third,
  for the usual substitution law. Rows in lists are indexed from zero.
  `.eq` is equality, `.le` is observation order, `.nle` its explicit
  failure, and `.yes` and `.no` give the sign of a unary predicate.
  [Signed facts](signed-extension.md) defines every predicate.
* `definitions.lean` expands every exported constant into shared
  applications of `S` (substitution), `K` (constant formation) and
  `J` (join). Entries named `a` followed by an integer are shared
  subexpressions. They need no separate vocabulary. `SHORTB, SHORTC`
  identify the particular short composition and exchange spellings
  in the background. The printer preserves distinct syntactic spellings.
* `traces.lean` lists the starting facts, every instantiated rule and
  the goal for each replay. The [guide](working-replays.md) identifies
  the families and row numbers. The replays include all premises.
  They do not assume a particular rule scheduling policy.

In all three files `▹` is application, `Term.comp f g` is composition
and `Term.join f g` is join. `Formal.push f g` is pointwise pairing,
spelled `S (B PAIR f) g` with composition `B` and pairing `PAIR`.
The identity is `I`, least fixed point is `Y` and the least program
is `BOT`.
These shorthands denote finite programs. Keep the definitions for
the chosen constants, including the logical keys. Treating the latter
as unrelated opaque symbols discards the proof of arithmetic strength.

## Choose one foundation

Include the common `background` once. Its nine rows comprise six closed
equations, the equality export, and the ordinary rules for `S,K`.
The algebra audit gives a way to discharge the calculation requirements
from existing laws. In particular check that the least fixed point
of identity is the least program (`Y I = BOT`) when using named
endpoints. Do not count that background again as new logic.

| Export | Added rows | Selection in `Foundation` | Purpose |
| --- | ---: | --- | --- |
| `reference` | 12 | `reference false` | [One predicate, range-restricted](two-variables.md) |
| `direct` | 16 | `direct false Direct.plain` | [Separate formation and ordinary substitution](direct-formation.md) |
| `named` | 16 | `direct false (Direct.small false)` | Replace the induction ends and comprehension output by [named applications](named-keys.md) |
| `cover` | 16 | `cover false false` | Expose a [reusable existential key](existential-keys.md) inside the request |

The export label `named` is a direct presentation. The more general
`Foundation.named` in Lean instead permits arbitrary name choices for
the reference. `Foundation.internal` omits the equality export in a
direct presentation. It is useful as a control for dependence on feedback.

The two `projected` rows can replace the first two logical rows of the
reference, or rows 4 and 5 of a direct presentation. This changes how
the first proof is read. Use the first Boolean parameter `true` for that
choice. The two `cancellation` rows replace the final separation fact
of the reference in `Foundation.cancellation false`. Do not simply
discard separation. [A countermodel](native-boundary.md) survives
eighteen comparison bridges, and [one small nonzero law](strict-cancellation.md)
makes a provable difference in the cancellation variant.

## Toggle individual blocks

Names below refer to the exported lists. Look up their definitions under
`Work.Menu` in [WorkMenu](../Hstar/Oracle/WorkMenu.lean) and
[WorkNativeMenu](../Hstar/Oracle/WorkNativeMenu.lean). The namespace
prefix is `Hstar.Observation.Completion.Reflection`. In the table
`reverseKeys` and `reverseExpansion` select `inductionKeys true`
and `expansion true`. Use `take` and
`drop` on a block to select specific rows. For example
`design (.direct false (Direct.small false)) [Menu.exports, Menu.zero]`
includes both blocks. There is no requirement to include a block just
because a row cites a constant or a predicate used elsewhere.

| Group | Export names | What to watch |
| --- | --- | --- |
| [Short logical steps](working-logic.md) | `action, split, forms, shape` | Add to the reference. For direct presentations, `forms.drop 3` avoids repeating three rows. |
| [Positive exchange](working-logic.md) | `equal, order, zero, strict, constants, dichotomy` | `equal[0]` is already in the background. `strict.take 4` needs no validity predicate. `constants` exchanges failed order with logical negation on constant programs. |
| [Formation and output shape](form-outputs.md) | `exports, outer, outputs` | `exports` uses only positive proof facts. Isolate the two-variable application scans in `outputs`. |
| [Validity](working-logic.md) | `valid, theorems, andRules, implication, validKeys, backwards, invalid` | Use `invalid.take 6` to avoid signed proof keys. |
| [Data guard](admissible-bridges.md) | `dataEq, dataLe, dataNle` | Guarded comparison exchanges with a callback. This optional instance uses Scott data. |
| [Refutation](working-logic.md) | `negative, nonzero, maskFail` | These blocks use negative proof evidence. Missing proofs supply no evidence. |
| [Naming](named-keys.md) | `requests, inductionKeys, reverseKeys, expansion, reverseExpansion` | Choose one argument order for shared partial applications. Expansion can require many terms. |
| [Existential witnesses](existential-keys.md) | `factor, collect, witnesses, bounds` | Compare the two keys with identical consumers. `collect` duplicates the factored comprehension clause. |
| [Recursion closures](recursion-closures.md) | `closures, recursion, tests, interval` | Separate closed facts from local applications. |
| [Fixed points](unique-rules.md) | `unique, notUnique, fixProof` | `notUnique` contains both signs. `fixProof.take 4` needs only positive proof keys. |
| [Independent recursion](uniqueness-logic.md) | `conditional, products, live` | Compare propagation of uniqueness through products and restrictions. |
| [Observers](observer-fusion.md) | `transport, deflations, scopes, callbacks, maskFusion` | Compare the general equation with a one-variable callback specialization. |
| [Masks](observer-fusion.md) | `mask, maskStrict, maskUnique, maskOrder` | Separate pure equations from the uniqueness and sequent paths. |
| [Support](support-laws.md) | `detector, iteration, post, signs, compare` | `compare` bypasses the shared logical zero-test pair. |
| [Boolean center](center-closure.md) | `endpoints, normal, complements, access` | Recognize sets and read coordinates without materializing a complement. |

## Controlling negative proof plans

Only thirteen optional rows explicitly require negative proof keys.
They are exactly `Menu.signed`. To keep `Proof` positive, leave out
`negative, nonzero, dataNle, maskFail` and use `shape.take 3`,
`invalid.take 6` and `fixProof.take 4` in place of the full blocks.
No row requires negative formation. To keep `Valid` positive too,
omit `invalid, backwards` and use `validKeys.take 2`.
Declaring a negative partner may activate additional contrapositives
on every mention of the positive tag, even with those rows disabled.
Distinguish the cost of declaring the partner from the cost of
adding those explicit rows.

## A small first experiment

Use the same starting classes, weights and background for the first
comparisons. Each foundation suffices on its own.

1. Compare `reference`, `direct` and `named` alone. Hold the constant
   vocabulary fixed once, then charge each variant for its own constants.
   Include `reference` with `action` and `split` to separate the effect
   of extra shortcuts from the cost of maintaining formation.
2. Add `exports, order, zero, strict.take 4` to each. Keep `Proof`
   positive. Compare native `signs, compare` against routes through
   uniqueness and proof keys. A native-only run with the same algebraic
   blocks controls for gains independent of the logic.
3. Try signed validity before enabling negative proof plans throughout
   the logical rules. Keep explicit order failures available. Add
   `negative, nonzero, dataNle, maskFail` in a separate run. Check
   which directions duplicate automatically generated contrapositives.
4. Compare `named` and `cover` with `witnesses, bounds` on both.
   [Cover.exact](../Hstar/Oracle/WorkCoverTransfer.lean) proves identical
   unbounded consequences for arbitrary extra rules. Any difference
   after correct finite saturation merits a missing-term audit.

For each comparison record new equalities, successful and failed
order comparisons on the **same panel of old program expressions**,
along with saturation time, peak space and joins per useful conclusion.
Compare expressions after merges, since raw class identifiers and
relation sizes can change. Separate gains already in the background,
facts only about proof keys, and consequences exported to ordinary
programs. Distinguish an absent class from an absent edge between
present classes. Replay success is diagnostic. No finite saturation
performance is inferred from these Lean proofs.
