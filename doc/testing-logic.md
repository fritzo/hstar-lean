# Testing logic

This file states what we want to prove about propositions as `SEMI`-valued
tests, which Section `sec:inhabited` of `papers/acombinator/main.tex` presents.
The logic is from Obermeyer's dissertation (2009), Sections 3.9 and 3.10. A
text copy is at [obermeyer-2009-automated-equational-reasoning.txt](references/obermeyer-2009-automated-equational-reasoning.txt), and the
relevant parts are around lines 3440-3800. Each conjecture records its status
here, and resolved ones name their Lean theorem.

## Why

Every closure is inhabited by `TOP`, so a type cannot serve as a proposition.
Propositions are instead tests, functions into `SEMI`, whose inhabitants are
exactly `BOT`, `I` and `TOP` (`Behavior.rawSemi_cases`). The truth values are:

```text
I     pass
BOT   fail
TOP   error
```

The paper claims only what is proved here, beyond the cases of `SEMI`.

## Definitions

Here `SEMI` is `rawSemi`, the arrow is `TypeClosure.arrow`, and `I` is
`Algebra.denote .identity`.

```text
TEST         = I -> SEMI                       -- arrow I rawSemi
v : SEMI     iff  v in {BOT, I, TOP}
or  p q      = \x. p x | q x
and p q      = \x. p x (q x) | q x (p x)
guard t M    = \x. t x M
```

`p` is a *test* when `TEST p = p`. `x` passes `t` when `t x = I`, fails when
`t x = BOT`, and errors when `t x = TOP`.

## Guarded equations and total data

`TestingLogic.tested t m` is `λx. t x (m x)`. For tests, guarded equality
and order are exactly the corresponding pointwise judgments on passing
inputs (`guardedEq_iff` and `guardedLE_iff`). Subtesting means inclusion of
passing inputs and is represented by `s = tested s t` (`subtest_iff`).
This orientation preserves both failure verdicts of the antecedent.

A `TestingLogic.Testable` consists of a closure, a test, and a proof
that its total inhabitants are exactly the encoded values. The totality
judgment requires both a fixed point of the closure and a passing test.
The checked instances cover unit, Boolean, product, sum, optional values,
Scott natural numbers, and Scott lists. The natural-number and list
characterizations use finite unfoldings of their tests to recover finite
values.

For these encodings, every total inhabitant has an affine representative.
[Data as affine terms](data-as-affine-terms.md) explains how
`Hstar.AffineData.AffineEncoding.total` uses the recovered value and why
the choice of numeral encoding matters.

`TestingLogic.each_pass_iff` says when enumerating codes yields a passing
witness for two tests. Any code on which their conjunction errors gives
the entire enumeration the error verdict.

`GuardedExport.Expr` is a total algebraic source language with structural
recursion on natural numbers and lists. `Expr.compile_sound` checks its
finite term compiler on encoded inputs. `guarded_compile_eq` and
`guarded_compile_implication` turn source proofs into tested equalities,
with Boolean terms representing the premises of conditional equations.
The `ExportExamples` module checks Boolean excluded middle, the Boolean
disjunction monoid laws, addition by zero, and list length on a nonempty
list.

## Conjectures

**TL1 (tests). Proved: `TestingLogic.isClosure_testType`,
`TestingLogic.isTest_iff`, `TestingLogic.testType_apply`.** `TEST` is a closure, and `TEST p = p` iff `p x` is one of
`BOT`, `I`, `TOP` for every behavior `x`. Also `TEST f = \x. SEMI (f x)`.

**TL2 (application on semibooleans). Proved: `TestingLogic.bot_app`,
`TestingLogic.identity_app`, `TestingLogic.top_app`,
`TestingLogic.semi_app_eq_comp`, `TestingLogic.isSemi_app`.** For `v` in `{BOT, I, TOP}` and any `y`,
`v y` is `BOT`, `y`, `TOP` respectively. For `v, w` in `{BOT, I, TOP}`,
`v w = v o w`, and `v w` is again in `{BOT, I, TOP}`.

**TL3 (connectives are tests). Proved: `TestingLogic.IsTest.or`,
`TestingLogic.IsTest.and`, `TestingLogic.testOr_apply_val`,
`TestingLogic.testAnd_apply_val`.** The tables are `Verdict.or` and
`Verdict.and` on `Verdict = fail | pass | error`, whose `val` is `BOT`, `I`,
`TOP`. If `p` and `q` are tests then `or p q` and
`and p q` are tests, with these pointwise values. Order the truth values
`BOT < I < TOP`.

```text
or:   the maximum of p x and q x.
and:  TOP if either is TOP; else I if both are I; else BOT.
```

**TL4 (laws). Proved, all laws hold; none is refuted.** On tests, prove or
refute each of the following, and give a pointwise counterexample for each
refutation:

- `or` and `and` are commutative, associative and idempotent.
- `\x. BOT` is a unit for `or`, and `\x. I` is a unit for `and`.
- `\x. TOP` absorbs both connectives.
- `and` distributes over `or`, and `or` distributes over `and`.

Lean: `testOr_comm`, `testOr_assoc`, `testOr_idem`, `testAnd_comm`,
`testAnd_assoc`, `testAnd_idem`, `testOr_bot`, `testAnd_identity`,
`testOr_top`, `testAnd_top`, `testAnd_testOr`, `testOr_testAnd`, all in
`TestingLogic`. Only `and` associativity, idempotence, unit and the two
distributive laws need the test hypotheses; the rest hold for all behaviors.
Pointwise, `or` is the maximum for `BOT < I < TOP` and `and` is the maximum
for `I < BOT < TOP`. Both are linear orders, so each distributes over the
other.

**TL5 (no negation). Proved: `TestingLogic.no_negation`,
`TestingLogic.no_test_negation`.** No behavior `n` satisfies `n BOT = I` and `n I = BOT`.
More strongly, no `n` sends `BOT` to `I` and `I` to `BOT`, even only on tests,
because application is monotone.

**TL6 (guards). Proved: `TestingLogic.guard_pass`, `TestingLogic.guard_fail`,
`TestingLogic.guard_error`, `TestingLogic.guard_cases`.** For a test `t`, `guard t M x` is `M` where `x` passes, `BOT`
where it fails, and `TOP` where it errors.

**TL7 (complexity, stretch). Proved: neither r.e. nor co-r.e.
(`TestingLogic.passes_not_re`, `TestingLogic.passes_not_co_re`).** Use the numbering of closed terms in
`PartrecCompiler` (`encodeTerm`, `ConvergesCode`, `convergence_re`,
`convergence_undecidable`, `le_identity_not_re`). For closed terms `t` and `x`
with `t` a test:

- `t x >= I` iff `t x` converges, so the pairs with `t x >= I` form an r.e. set.
- `t x <= I` iff `t x BOT` diverges, so the pairs with `t x <= I` form a co-r.e.
  set.
- Hence "x passes t" is the intersection of an r.e. and a co-r.e. set.

Prove whether "x passes t", over all closed tests `t` and terms `x`, is r.e.,
co-r.e., or neither. The dissertation claims it is complete for differences of
r.e. sets, and that is not needed here.

Lean (`Hstar/Archive/TestingLogicComplexity.lean`): `test_identity_le_iff_converges`
and `test_le_identity_iff_not_converges` give the two comparisons for closed
tests. `applyConvergesCode_re` and `applyBotConvergesCode_re` show the pairs
with `t x`, respectively `t x BOT`, convergent are r.e., and `passesCode_iff`
writes `PassesCode` as `TestCode` and the first set minus the second. The
test `SEMI` alone gives both lower bounds: `x = J I (DIV h)` passes iff `h`
diverges, and `x = h I (K I)` passes iff the compiled halting numeral `h`
converges. Hence `passes_not_re`, `passes_not_co_re` and `passes_undecidable`.
Completeness for differences of r.e. sets is not formalized.
