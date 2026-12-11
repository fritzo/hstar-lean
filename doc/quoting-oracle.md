# Quoting and the oracle QLESS

Future-work foundation for adding extensional codes and a reflection oracle
`QLESS` to H\*, following the uniform Q-lifting
`QF {x1} ... {xn} = {F x1 ... xn}`:

| name | type | law |
| --- | --- | --- |
| `EVAL` | `code → any` | `EVAL {x} = x` |
| `QAPP` | `code → code → code` | `QAPP {f} {x} = {f x}` |
| `QUOTE` | `code → code` | `QUOTE {x} = {{x}}` |
| `QLESS` | `skj → code → SEMI` | `QLESS {a} {m} = [LESS a (m QLESS)]` |

`QLESS` returns a `SEMI` verdict (`I` pass, `BOT` fail; see
[testing-logic.md](testing-logic.md)).

## Checked foundations

- **Free codes (`Hstar/Quoting.lean`):** Scott encodings `quote x` with
  definable `EVAL`, `QAPP`, `QUOTE`, Kleene's second recursion theorem
  (`denote_fixTerm`), and the flat code check `CODE`. Quoting is intensional
  on free codes (`not_exists_quote_behavior`, `QAPP_EVAL_QUOTE_ne`), so the
  comonad holds only up to an extensional quotient.
- **Extensional codes (`Hstar/ExtensionalCodes.lean`):** `QT x` quotes the
  least-indexed term representing the behavior `x`. `QT` is injective,
  flat (`QT_le_QT_iff`), proper (`not_QT_le_bot`, `not_top_le_QT`), decoded
  by `EVAL`, and non-monotone. One check round `CODE1` is not idempotent.
- **Completed constants (`Hstar/CompletedConstants.lean`):** `OTerm`
  semantics `osem X t` for a constant given by a directed family `X` of
  definable approximants in the completed observation order, proved to be a
  precongruence agreeing with contextual preorder (`osem_le_iff_contextual`).
- **Joint completion (`Hstar/JointOracle.lean`):** the comparison and
  normalization approximants vary independently in a single directed
  family of pairs (`OTerm.directed_pairApprox`). Projecting either
  constant preserves its standalone semantics. The joint meanings of
  evaluation, quoted application, and iterated quoting on the extensional
  codes of pure behaviors are `meaning_eval_QT`, `meaning_qapp_of_eq`, and
  `meaning_quoteCode_of_eq`.
- **Subtest oracle (`Hstar/SubtestOracle.lean`):** `subtestOperator_type`
  checks the curried code-to-code-to-semiboolean type on joint-model terms.
  On extensional quotes of pure tests, `subtestOracle_pass_iff`,
  `subtestOracle_fail_iff`, and `subtestOracle_error_iff` give the exact
  verdicts. An error at a passing input takes precedence over a failure
  at another input, and a malformed code on either side gives an error.
  `meaning_quotedNot` interchanges pass and failure on quoted verdicts and
  preserves error.
- **The stratified oracle (`Hstar/QLess.lean`):** `qlessTable` is the least
  fixed point of `R ↦ {(a, m) | embed a ≤ sem R m}`, monotone because `a` is
  oracle-free. `QLESS` decides H\* order on oracle-free right sides
  (`QLESS_const`, `eq_iff_qless`), respects H\* equality (`QLESS_congr`),
  returns `SEMI` values, and is invariant under `CODE`. Allowing the oracle
  on the left yields a diagonal obstruction with no fixed point
  (`unstratifiedStep_ne`).
- **Theory transfer & model (`Hstar/OracleTransfer.lean`,
  `Hstar/Pomagma/Oracle.lean`, `Hstar/Archive/Norm.lean`):** Transfers
  instance-wise identities, pointwise extensionality, BOT/TOP reflection,
  Y/V induction, and finite-type case splits to SKJO (noting TOP is not
  compact, `not_compact_top`), proves the proposed `oracle.theory` rules,
  and defines `NORM` as a completed constant.

## Strength of the comparison oracle

`QLess.mem_tableIndex_iff_forall_arithmetic_closed` expresses membership in
the comparison table with a universal quantifier over sets of natural
numbers. Its matrix quantifies over numerical term indices, finite lists,
and primitive recursive convergence certificates. `QLess.Trees.accessibility_reduces_to_qlessTable`
gives a primitive recursive reduction from accessibility in any computable
predecessor relation, where accessibility means the absence of an infinite
chain of predecessors from the given node. The uniform well-founded-tree
normal form therefore gives lightface Pi-1-1 completeness. Pi-1-1 denotes
predicates definable by a universal set quantifier with an arithmetical
matrix. [Jech, *Set Theory*, Theorem 25.3](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/25-descriptive_set_theory.pdf#page=5)

The total Boolean predicates of the comparison model are exactly the
lightface Delta-1-1, or hyperarithmetic, predicates. Both a Delta-1-1
predicate and its complement have computable well-founded-tree
presentations. `computesPredicate_of_complementary_accessibility` combines
their two positive oracle answers into a single finite program. Conversely,
`computesPredicate_reduces_both` reduces each Boolean outcome of a program
with computable syntax to membership in the table. The implications about
the analytical hierarchy use the classical normal form; the program
construction, both reductions, and the arithmetical matrix are checked in
Lean. [Recursive Functions, §3.2](https://plato.stanford.edu/archives/spr2026/entries/recursive-functions/)

`representative_eq_iff_sameObservations` characterizes the normalization
table on pure codes by arithmetic minimization over the indices of
observationally equivalent terms.

## Remaining work

Further transfer of closure and admissible-pair laws is tracked in
[todo.md](todo.md#quoting-and-the-oracle).
