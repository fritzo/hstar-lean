# Quoting and the oracle QLESS

For incremental reasoning, start with one known spelling of a term and
add alternatives as equality proofs arrive. The [semiset construction](semiset-codes.md)
does this with the comparison oracle `QLESS` alone. It supports evaluation,
application and comparison without selecting a canonical spelling.

## Free syntax and the canonical alternative

Here `{t}` is the free Scott encoding of a syntax tree `t`. The table
describes operations on syntax codes. These input and output descriptions
do not assert global arrow-cast equations.

| name | inputs and output | law |
| --- | --- | --- |
| `EVAL` | `code → any` | `EVAL {x} = x` |
| `QAPP` | `code → code → code` | `QAPP {f} {x} = {f x}` |
| `QUOTE` | definable behavior → code | `QUOTE x` codes the canonical representative of `x` |
| `QQUOTE` | `code → code` | `QQUOTE {x} = {{x}}` |
| `QLESS` | `skj → code → SEMI` | `QLESS {a} {m} = [LESS a (m QLESS)]` |

`QLESS` returns a `SEMI` verdict (`I` pass, `BOT` fail; see
[testing-logic.md](testing-logic.md)).

## Checked foundations

- **Free codes (`Hstar/Oracle/Quoting.lean`):** Scott encodings `quote x` with
  definable `EVAL`, `QAPP`, `QQUOTE`, Kleene's second recursion theorem
  (`denote_fixTerm`), and the flat code check `CODE`. Quoting is intensional
  on free codes (`not_exists_quote_behavior`, `QAPP_EVAL_QQUOTE_ne`), so the
  comonad holds only up to an extensional quotient.
- **Extensional codes (`Hstar/Oracle/ExtensionalCodes.lean`):** `QUOTE x` quotes the
  least-indexed term representing the behavior `x`. `QUOTE` is injective,
  flat (`QUOTE_le_QUOTE_iff`), proper (`not_QUOTE_le_bot`, `not_top_le_QUOTE`), decoded
  by `EVAL`, and non-monotone. One check round `CODE1` is not idempotent.
- **Completed constants (`Hstar/Oracle/CompletedConstants.lean`):** `OTerm`
  semantics `osem X t` for a constant given by a directed family `X` of
  definable approximants in the completed observation order, proved to be a
  precongruence agreeing with contextual preorder (`osem_le_iff_contextual`).
- **Joint completion (`Hstar/Oracle/Joint.lean`):** the comparison and
  normalization approximants vary independently in a single directed
  family of pairs (`OTerm.directed_pairApprox`). Projecting either
  constant preserves its standalone semantics. The joint meanings of
  evaluation, quoted application, and iterated quoting on the extensional
  codes of pure behaviors are `meaning_eval_QUOTE`, `meaning_qapp_of_eq`, and
  `meaning_quoteCode_of_eq`. Quoted application preserves identity and
  composition. Applying quoted evaluation to an iterated quotation
  recovers the original code (`qapp_eval_quoteCode_of_eq`).
- **Subtest oracle (`Hstar/Oracle/Subtest.lean`):** `subtestOperator_type`
  checks the curried code-to-code-to-semiboolean type on joint-model terms.
  On extensional quotes of pure tests, `subtestOracle_pass_iff`,
  `subtestOracle_fail_iff`, and `subtestOracle_error_iff` give the exact
  verdicts. An error at a passing input takes precedence over a failure
  at another input, and an input sent to `TOP` by the code cast gives an error.
  `meaning_quotedNot` interchanges pass and failure on quoted verdicts and
  preserves error.
- **The stratified oracle (`Hstar/Oracle/QLess.lean`):** `qlessTable` is the least
  fixed point of `R ↦ {(a, m) | embed a ≤ sem R m}`, monotone because `a` is
  oracle-free. `QLESS` decides H\* order on oracle-free right sides
  (`QLESS_const`, `eq_iff_qless`), respects H\* equality (`QLESS_congr`),
  returns `SEMI` values, and is invariant under `CODE`. Allowing the oracle
  on the left yields a diagonal obstruction with no fixed point
  (`unstratifiedStep_ne`).
- **Theory transfer (`Hstar/Oracle/Transfer.lean`):** Instance-wise
  identities, pointwise extensionality, BOT and TOP reflection, and
  least-fixed-point induction hold for terms using a completed constant.
  The result `not_compact_top` explains why TOP reflection uses extensionality.

In the joint model, `osem_intersection_eq_comp` proves that the common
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

Joint observations also have a lightface Pi-1-1 upper bound.
`mem_meaning_iff_forall_arithmetic_closed` expresses convergence as a
finite certificate valid relative to every closed comparison table.
Each normalization row is checked against the arithmetical
least-representative condition `representativeIndex`. Only the finite
comparison subtable refers to the quantified set.

`computesPredicate_iff_hyperarithmetical` proves that the total
Boolean predicates of the joint model are exactly the lightface
Delta-1-1, or hyperarithmetical, predicates. A predicate is in that
class if it and its complement are both lightface Pi-1-1. Both
Boolean outcomes of a joint program can be recognized by positive
observations, which gives the upper bound. Conversely, the two trees
for a predicate and its complement give one finite comparison program.
The joint model runs it using the comparison projection.

`computesSemiPredicate_iff_coanalytic` characterizes programs returning
the identity on success and bottom on failure. A single trace with the
greatest behavior as argument detects success. Conversely, `QLess.semidecide`
uses a single comparison query for each input.

## Finite evidence and oracle limits

**Using answers.** For an increasing sequence of tables,
[`QLess.meaning_iUnion`](../Hstar/Oracle/SemisetLearning.lean) proves
that the meaning of each fixed oracle term at the union is the
supremum of its stage meanings. Each finite subtable fits in one
stage. This gives the [limit of partial names](semiset-codes.md#learning-from-a-growing-theory).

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

## Canonical codes and the cost of normalization

The alternative `NORM` chooses the least numerical representative.
Finding another equivalent tree does not certify minimality. Even the
first known spelling can be wrong as a guess at the final canonical
code, and distinct syntax codes are incomparable. Joining guesses under
`CODE` gives the greatest behavior. This makes canonical codes awkward
for incremental reasoning. Their role here is to support existing
results on iterated quotation and subtests, and to compare oracle strength.

### Eliminating normalization

`JointOracle.meaning_normFromQLess` identifies the whole normalization
operator with a finite comparison program. For each pair of syntax trees,
the program tests whether the second is the least representative of the
first and guards the corresponding lookup row. `PlotkinFlat.embed_each`
justifies both enumerations in the trace completion. The argument retains
the original code cast inside every row, so the equality covers malformed
inputs too. `JointOracle.meaning_translate` substitutes the resulting pair
of operators in any joint term and preserves its completed meaning.
The guard is selected by existence in Lean. The theorem supplies a finite
witness without an executable extraction procedure.

### Closure for the canonical representation

`JointOracle.extCheck` joins the free code cast with a clash test against
the normalized code. `EXTCODE` takes the least closure of this check.
`EXTCODE_fixed_iff` characterizes fixed points among arbitrary joint
terms. The free code cast must fix the input and the clash verdict must
lie below it. This avoids assuming that every free code fixed point is a
syntax tree or an endpoint. Bottom and canonical codes are fixed.
Noncanonical syntax and inputs rejected by the free cast go to the
greatest behavior. Idempotence of the check itself remains open.

There is a general obstruction to making these the only inhabitants.
`extra_fixed_of_fixes_QUOTE` applies to **every** joint closure fixing
all canonical codes. Two different canonical application trees share
a nonbottom lower bound, the application node with both children missing.
By extensivity and monotonicity, casting this node still gives a
nonbottom lower bound of both trees. By idempotence it is a fixed point.
No full syntax code lies below two distinct codes.

For the specific casts, `extra_EXTCODE_inhabitant` also gives a pure
witness. It ignores four arguments and returns the false selector.
Every syntax test fails, so both casts fix it and normalization sends
it to bottom.

The raw operations fail the proposed global arrow equations.
`precompose_EXTCODE` shows that any such arrow inhabitant must ignore
precomposition with the input cast. A noncanonical spelling of bottom
still evaluates to bottom, but casting first makes evaluation return the
greatest behavior. Similarly, quotation and application to a fixed code
produce proper codes before the cast and errors afterwards. See
`not_eval_type`, `not_quoteOperator_type` and `not_qappOperator_type`.
`typedQuote` and `typedQapp` include explicit arrow casts. Their type
equations hold globally, and their computation laws hold on any terms
denoting canonical codes.

`meaning_norm_CODE` proves that normalization absorbs the free input
cast. `meaning_norm_error` covers inputs rejected by that cast.
`EXTCODE_norm_quote` covers every free syntax tree. This last equation
fails on some fixed points of the free code cast.

In fact `norm_surjective_on_CODE` realizes **any** embedded behavior
as the result of normalizing a fixed point of `CODE`. Its input answers
only the first leaf test. In place of the expected identity it returns
a strict function delivering the chosen value on every syntax code.
No second leaf test can trigger the clash check. Selecting the invisible
witness above or a noncanonical syntax tree refutes the proposed global
laws. The checked counterexamples are `not_norm_idempotent`,
`not_norm_after_EXTCODE`, `not_EXTCODE_after_norm` and `not_norm_type`.
They concern the specified finite lookup tables, including their behavior
on nonsyntax inputs.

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
`lake build`. The reduction imports the semidecision proof.

```sh
for module in Reduction FirstOrder ForallExists FiniteRange Total CodeObstruction
do
  LEAN_NUM_THREADS=2 lake env leanchecker --fresh "Hstar.Oracle.$module" || exit 1
done
```
