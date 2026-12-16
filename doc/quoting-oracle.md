# Quoting and the oracle QLESS

For incremental reasoning, start with one known spelling of a term and
add alternatives as equality proofs arrive. The [semiset construction](semiset-codes.md)
does this with the comparison oracle `QLESS` alone. It supports evaluation,
application and comparison without selecting a canonical spelling.

## Free syntax and extensional names

Here `{t}` is the free Scott encoding of a syntax tree `t`. The table
describes operations on syntax codes. These input and output descriptions
do not assert global arrow-cast equations.

| name | inputs and output | law |
| --- | --- | --- |
| `EVAL` | `code → any` | `EVAL {x} = x` |
| `QAPP` | `code → code → code` | `QAPP {f} {x} = {f x}` |
| `QUOTE` | definable behavior → code | `QUOTE x` abbreviates `quote (termOf x)` in Lean |
| `QQUOTE` | `code → code` | `QQUOTE {x} = {{x}}` |
| `QLESS` | `code → code → SEMI` | `QLESS {a} {m} = [LESS a (m QLESS)]` |

`QLESS` returns a `SEMI` verdict (`I` for pass, `BOT` for failure and `TOP` for error, see
[testing-logic.md](testing-logic.md)).

For rules usable with incomplete comparison evidence, see
[local quotation guards](quotation-sequents.md#local-rules-for-partial-quotation).
For eliminating queries after shared substitutions, see
[open fusion](quotation-sequents.md#open-fusion).

## Checked foundations

- **Free codes (`Hstar/Oracle/Quoting.lean`):** Scott encodings `quote x` with
  definable `EVAL`, `QAPP`, `QQUOTE`, Kleene's second recursion theorem
  (`denote_fixTerm`), and the flat code check `CODE`. Quoting is intensional
  on free codes (`not_exists_quote_behavior`, `QAPP_EVAL_QQUOTE_ne`), so the
  comonad holds only up to an extensional quotient.
- **Chosen spellings ([ExtensionalCodes.lean](../Hstar/Oracle/ExtensionalCodes.lean)).**
  `termOf x` supplies one tree denoting the behavior `x`. The external
  shorthand `QUOTE x` is useful for stating rules on closed inputs.
  It is injective, flat, proper, decoded by `EVAL` and non-monotone.
  The oracle can take any spelling. A prover need never compute
  `termOf` or replace a spelling it already has.
- **Extensional names ([semiset-codes.md](semiset-codes.md)).**
  `Semiset.name x` packs all spellings of `x`. The
  [three quotation laws](quotation-sequents.md#what-the-laws-determine)
  characterize it among packed sets. `Semiset.qapp` expands application
  results. A consumer that respects contextual equality can use
  nonempty sound samples instead.
- **Completed constants (`Hstar/Oracle/CompletedConstants.lean`):** `OTerm`
  semantics `osem X t` for a constant given by a directed family `X` of
  definable approximants in the completed observation order, proved to be a
  precongruence agreeing with contextual preorder (`osem_le_iff_contextual`).
- **Subtesting ([Subtest.lean](../Hstar/Oracle/Subtest.lean)).**
  `Subtesting.subtestOperator_type` proves the curried type
  `CODE → CODE → SEMI` in the completed comparison model.
  `subtest_spelling` works on any two spellings of pure tests.
  `subtest_partial` lifts it to two represented nonempty sound samples.
  `quotedNot_spelling` interchanges pass and failure and preserves error
  for every spelling of a semiboolean verdict.
- **The stratified oracle (`Hstar/Oracle/QLess.lean`):** `qlessTable` is the least
  fixed point of `R ↦ {(a, m) | embed a ≤ sem R m}`, monotone because `a` is
  oracle-free. `QLESS` decides H\* order on oracle-free right sides
  (`QLESS_const`, `eq_iff_qless`), respects H\* equality (`QLESS_congr`),
  returns `SEMI` values, and is invariant under `CODE`. Allowing the oracle
  on the left yields a diagonal obstruction with no fixed point
  (`unstratifiedStep_ne`).
- **Completed semiset oracles (`Hstar/Pomagma/CompletedOracle.lean`):**
  Wraps `QLess` for boxed semisets (`Semiset.name`) with `CODE` on both inputs
  and `SEMI` on output (`wrapOracle`). Exposes two `Closed` (`OTerm`) constants:
  flat `Completed.qless` (`QLESS {a} {b} = [a <= b]` for `SKJDefinable a, b`)
  and recursive `Completed.oless` (`OLESS {a} {m} = [a <= m OLESS]` via
  `denote_fixTerm`, so `m` receives the same semiset oracle `OLESS`), with
  `qless_eq_oless_k`, `SEMI`-typing, `CODE`-invariance, strictness, pair-clash,
  and diagonal non-SKJ-definability proofs.
- **Hybrid Literal-Huffman oracles (`Hstar/Oracle/HybridQLess.lean`,
  `Hstar/Pomagma/CompletedHybridOracle.lean`):**
  Conjugates `Semiset.sem .oracle` directly onto any sum-rooted
  `HuffmanCode.CodeShape` via a pure structural translator `toFree` and
  Kleene's second recursion theorem (`Quoting.fixTerm`). On
  `CompletedHybridCodes.codeShape` (the static 5-constructor code with literal
  payloads `INR x`, `QAPP`, `QJOIN`, `QBOT`, `QTOP`), every canonical code
  (`CODE a = a` and `TESTCODE a = I`) already evaluates to a pure `Behavior`,
  so `OLESS` and `QLESS` require neither an external `QUOTE` operation nor an
  `SKJDEFINABLE` stratification guard. `CompletedHybridOracle` proves
  `closed_oless`, `closed_qless`, `SEMI`-typing, `CODE`-invariance, strictness,
  `qless_eq_oless`, exact reflection (`oless_true`, `oless_false`,
  `qless_true`, `qless_false`), and answer re-checking (`qless_recheck`).
- **Pointwise vs. global semiset operations (`Hstar/Pomagma/Completed.lean`):**
  Application in `Completion` distributes over joins on the left
  (`Semiset.consume_pure`), so any pure combinator `box g` maps pointwise over
  a packed semiset `pack s` without consulting `QLESS`:
  - `Completed.evaluator` (`EVAL = box Quoting.EVAL`) is `SKJDefinable`; on
    `QUOTE x`, every spelling `t` of `x` evaluates to `x`, so the join
    collapses to `x` (`evaluator_quote`).
  - `Completed.qquote` (`QQUOTE = box qquoteInner`) is `SKJDefinable`; it maps
    `pack s` pointwise to `pack {box (quoteTerm t) | t in s}`, satisfying
    `EVAL (QQUOTE (QUOTE x)) = QUOTE x` (`evaluator_qquote_quote`) and
    injectivity (`eq_of_qquote_quote_le`). Because it does not expand H\*
    classes, `QQUOTE (QUOTE x)` is neither `QUOTE (QUOTE x)` (outside the pure
    domain of `QUOTE`) nor fixed by `CODE` — in fact `CODE (QQUOTE (QUOTE x)) = TOP`
    (`code_qquote_quote_eq_top`), as forced by `no_self_quoting_extensional_code`.
  - `Completed.code` (`CODE`) and `Completed.qapp` (`QAPP`) are `Closed` but
    not `SKJDefinable` (`not_skjDefinable_code`, `not_skjDefinable_qapp`),
    because they perform global operations over the semiset: closing under H\*
    equivalence classes (`Semiset.expand`, which is not r.e. even for `BOT`)
    and, for `CODE`, detecting semantic clashes (`code_join_quote_eq_top`).
- **Theory transfer (`Hstar/Oracle/Transfer.lean`):** Instance-wise
  identities, pointwise extensionality, BOT and TOP reflection, and
  least-fixed-point induction hold for terms using a completed constant.
  The result `not_compact_top` explains why TOP reflection uses extensionality.

For a directed family of approximants, `osem_intersection_eq_comp` proves that the common
closure of two casts is their composition under a one-sided commutation
inequality. `osem_aConstructor_comp_test`, `osem_aConstructor_natural`,
and `osem_pair_le_aConstructor` prove the three admissible-pair
specification laws on completed terms. `osem_aConstructor_sup` transfers
preservation of binary joins of callbacks. `osem_eq_A_of_laws` proves
that the three laws determine the constructor even when the candidate
uses a completed constant. The proof bounds each approximation by
rounding its product observations through admissible pairs.

`subtestOracle_left_antitone_of_le` orders the full verdicts when the
larger antecedent has no passing input that makes the consequent error.
`subtestOracle_left_antitone_counterexample` exhibits the obstruction to
removing that premise. The empty test gives a vacuous pass, while an
everywhere-passing test exposes the consequent's error.

`CompletedGenerators` interprets covariance and contravariance as the two
orders of composition of admissible pair instances. Literal payloads can
use completed constants. `CastGenerator.cast_isClosure`,
`cast_joinPreserving`, and `cast_isStrict` give the closure, binary join,
and bottom laws. A trace of a cast uses one shared admissible-pair
instance whose retraction preserves binary joins.

`CompletedClosureLaws` lifts both commutation inequalities through the
closure operator. One direction uses leastness, and the other uses
binary join preservation and finite closure iteration. Its
`PreservesClosures` certificates compose through constant functions,
intersection, arrows and the semiboolean cast. The certificate yields the
recursive unfolding equation for the least fixed point within closures.

## Logical strength

See [Implicit observability and QLESS](implicit-observability.md) for
the proposed scientific interpretation, its limits and the open question
of how much oracle evidence each total experiment needs.

The numerical comparison table is complete for lightface Pi-1-1
predicates. These are predicates of a natural number defined by a
universal sequence quantifier followed by numerical arithmetic, with
no external oracle parameters. Set and sequence quantification give
equivalent forms here. `tableIndex_coanalytic` proves the upper bound,
and `coanalytic_reduces_to_tableIndex` proves primitive recursive
many-one completeness. The proof of
`Coanalytic.has_computable_accessibility` constructs a finite-prefix
tree from the arithmetic formula. Its branches supply the sequence
and the choices for the numerical existential quantifiers.

[`QLess.observation_coanalytic`](../Hstar/Oracle/Strength.lean) gives
the same upper bound on observing a program whose syntax index depends
primitive recursively on its input. The certificate for one observation
consists of a finite comparison subtable and a convergence witness.
`mem_meaning_iff_forall_arithmetic_closed` quantifies over all closed
comparison tables. The least such table is itself closed, and a
certificate valid there also works in every larger table.

`QLess.computesPredicate_iff_hyperarithmetical` proves that the total
Boolean predicates are exactly the lightface Delta-1-1 predicates.
Equivalently, the predicate and its complement are both lightface
Pi-1-1. Both Boolean outcomes can be recognized by positive observations.
Conversely, the two trees for a predicate and its complement give one
finite comparison program.

`QLess.computesSemiPredicate_iff_coanalytic` characterizes programs
returning identity on success and bottom on failure. A single trace
with the greatest behavior as argument detects success. Conversely,
`QLess.semidecide` uses a single comparison query for each input.

## Finite evidence and oracle limits

**Using answers.** For an increasing sequence of tables,
[`QLess.meaning_iUnion`](../Hstar/Oracle/SemisetLearning.lean) proves
that the meaning of each fixed oracle term at the union is the
supremum of its stage meanings. Each finite subtable fits in one
stage. This gives the [limit of partial names](semiset-codes.md#learning-from-a-growing-theory).

**One subtable per experiment.** [`QLess.ComputesPredicate.support`](../Hstar/Oracle/HyperarithmeticalSupport.lean)
preserves the exact meaning of a total Boolean program on all inputs
using a hyperarithmetical subset of true comparison rows.
`QLess.no_uniform_support` rules out sharing one such subset across all
programs, even those computing constant truth. See the
[selection argument](implicit-observability.md#3-how-little-evidence-suffices).

[ComputesPredicate.bounded](../Hstar/Oracle/Boundedness.lean) also
bounds the stages needed to justify those rows by one computable
ordinal for the whole experiment. Across all programs, even ones
that always return true, the [exact common bound](../Hstar/Oracle/ClosureOrdinal.lean)
is the supremum of the presented ordinals (`preserves_true_iff`).

**Justifying answers.** By [`QLess.Follows`](../Hstar/Oracle/QLessInduction.lean)
each observation of the pure left side must be covered by a successful
observation of the right program using some finite subtable. The
subtable can depend on the observation.

[QLessContinuity.lean](../Hstar/Oracle/QLessContinuity.lean) separates
these two operations. Write `round 0` for the empty table and
`round (n+1)` for `QLess.step (round n)`. These are semantic rounds,
each already capable of infinitary reasoning. By `expand_step`, a
single step from **any** table suffices to expand every pure seed to
its full name. The relevant constant programs ignore their oracle.

Yet `round_strict` proves that even the union of all finite rounds
misses true comparisons. Encode a query for each natural number using
[`query_mem_step_iff`](../Hstar/Oracle/QLessTrees.lean). Each positive
integer asks for all smaller positive integers. Its query first appears
at the round numbered by that integer. Zero asks for every positive
integer. At each finite round some child is missing. At the union all
children are present, so zero enters on the very next step.

Consequently `step_iUnion_ne` refutes preservation of increasing unions
by the defining operator. The same example gives `no_finite_support`.
Some comparison follows from a sound table but follows from none of
its finite subtables. This leaves room for finite proofs using other
principles such as induction.

**A positive fragment.** [QLessSupport.lean](../Hstar/Oracle/QLessSupport.lean)
proves `finite_support` when the right program takes only finitely many
values on finite subtables. Directedness turns a maximal such value
into a greatest one. One finite subtable therefore preserves the entire
result, simultaneously for every left operand. `semi_support` and
`bool_support` apply this to an arbitrary program followed by the
semiboolean or Boolean cast. The cast constrains every approximant.
A restriction on the final value alone would require another proof.
These existence results give no stopping test for a search.

## Checking subtests with one oracle

Let `s` and `t` be pure tests and let `b x = s x (t x)`. On a passing
input of `s`, the result `b x` is exactly `t x`. On every other input
it agrees with `s x`. Construct a free spelling of `b` by quoted
application and ask two questions.

1. Does `s <= b` hold? By `left_le_tested_iff` this witnesses absence
   of failure on all passing inputs.
2. Is the join of `b` and `s` behaviorally different from `s`? By
   `tested_le_left_iff` this witnesses an error on a passing input.
   [`Semiset.different`](../Hstar/Oracle/SemisetCheck.lean) implements
   the positive inequivalence test with the same comparison oracle.
   Distinct spellings alone provide no evidence of an error.

The second answer contributes `TOP` on success, so an error takes
precedence over a failure elsewhere. The guard in `quotedClash` keeps
a missing left code at bottom. A separate code check detects malformed
inputs on either side. The exact three outcomes are
`subtestOracle_pass_iff`, `subtestOracle_fail_iff` and
`subtestOracle_error_iff`. The inequivalence query uses a classically
chosen program. The proof establishes its existence and denotation,
without a cost bound or an extracted implementation.

## A limit of free-code closures

[`Quoting.extra_fixed_of_fixes_QUOTE`](../Hstar/Oracle/CodeObstruction.lean)
applies to any completed closure fixing the chosen free codes. Two
distinct application trees share a partial application with missing
children. Its cast lies below both trees and above that nonbottom
partial application. This gives a fixed point distinct from either
endpoint and from every complete free code. The proof works for any
nonempty directed family of approximants.

Two model-independent quoting obstructions on `Observation.Completion` are
checked in [QuotingObstructions.lean](../Hstar/Oracle/QuotingObstructions.lean):

- `Quoting.no_completed_qapp`: no flat `quote : Completion → Completion`
  (even just `¬ quote BOT ≤ quote I`) admits a continuous `qapp : Completion`
  satisfying `qapp (quote f) (quote x) = quote (f x)` for all `f, x : Completion`.
- `Quoting.no_self_quoting_extensional_code`: no domain `D : Set Completion`
  containing all pure SKJ behaviors and closed under application and quotation
  can contain extensional `code`, `qapp`, and `qquote` together (with `quote TOP`
  proper).

## Finite casts

`Completion.app_of_finite_range` shows that applying a pure finite-range
operator to any completed input attains its result on a concrete behavior
below the input. Directedness makes a maximal image greatest. In particular,
`Completion.semi_fixed_iff` and `Completion.bool_fixed_iff` give exactly
the embedded pure fixed points, including bottom and the greatest value.
For recursive casts, `GuardedExport.Ty.completed_total_iff` proves an
exact result under the additional totality test. For all five source type
constructors, every completed fixed point passing its test is the embedding
of an encoded source value. A concrete approximation already passes the
finite-range test. Every larger approximation, after casting, encodes the
same value by discreteness. The result includes natural numbers, products
and lists, leaving untested partial and infinite inhabitants unclassified.

## Guarded export

`GuardedExport` compiles a typed core with exact total data and
structural recursion to pure terms. Its guard tests the input and
certifies that the cast input decodes to a source value.
`meaning_forallOracle` and `meaning_implicationOracle` translate
Boolean assertions and implications from that core to quoted
subtest queries. Their outputs are identity for truth and bottom for a
source counterexample.

`GuardedExport.Formula` extends Boolean atoms with negation, conjunction,
disjunction and both quantifiers over every source type. A binder appends
its value to the environment as the right field of a product.
`Expr.primrec_eval` handles both structural recursors. Consequently
`Formula.arithmetical` applies at arbitrary quantifier depth.
`Formula.compile_spec` uses one finite comparison program per formula,
taking the numerical encoding of the environment as a Scott numeral.
`Formula.sentence_spec` supplies the unit environment for closed sentences.
`Formula.forall_agrees` checks agreement with the direct universal query.
`forallExists_agrees` checks a second implementation for a universal
followed by an existential. It enumerates syntax codes with `each`,
decodes their numerical indices as candidate witnesses, and uses one
outer subtest over guarded natural numbers. Every source value occurs
because encoding followed by decoding returns that value.
The compiler uses classical choice of a program satisfying the specification.

The source syntax is a standalone typed core. Extraction from arbitrary
Lean declarations is outside the verified translation contract.

## Review

Run `lake test` to check the pinned statements, axiom reports, imports
and generated index. For fresh kernel replay, run the following after
`lake build`. The universal-existential export imports the subtest
and semidecision proofs.

```sh
for module in ForallExists FiniteRange Total CodeObstruction HybridQLess
do
  LEAN_NUM_THREADS=2 lake env leanchecker --fresh "Hstar.Oracle.$module" || exit 1
done
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Pomagma.CompletedHybridOracle
```
