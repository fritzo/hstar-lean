# Discovering sequents for quotation and comparison

This is a research programme for Lean. The intended applications are
Pomagma's E-graph inference engine and its AffineStore reducer. The
checked results below concern denotations. The [open milestones](todo.md#extensional-quotation-and-comparison)
concern their use in inference and reduction.

The [A combinator paper](../papers/acombinator/main.tex) separates a
semantic characterization from derived laws that make inference useful.
Try the same separation here. First give a model of the proposed
operations. Then ask which small collections of rules recover useful
consequences without searching through representatives. Soundness of
each rule, uniqueness of the model, completeness for a fragment and
performance of an implementation are four different claims.

## What counts as a rule

Use **sequent** for the source language in Pomagma's query compiler
design. For example, with atomic statements `A`, `B`, `C` and `D`,

```text
A, B |- C, D
```

means that for every assignment of the free variables, if both antecedents
hold then at least one succedent holds. A lone fact has no antecedents
and one succedent. A Horn rule in the normalized language has a
conjunction of premises and one conclusion, where even a negative fact
such as `NLESS` can be a stored atom.

Write `~A` for an expressible complement of `A`. When each complement
is a single available atom, the example permits four directions.

```text
A, B, ~D |- C
A, B, ~C |- D
B, ~C, ~D |- ~A
A, ~C, ~D |- ~B
```

Knowing just `A` and `B` licenses neither individual conclusion.
These directions implement propagation with explicit evidence. They
do not implement arbitrary reasoning by cases.

- `LESS x y` means that behavior `x` is below `y` in contextual order.
  `NLESS x y` certifies the failure of that comparison. If both are
  absent, the comparison is unknown.
- `EQUAL x y` means equality. In a partial order its negation is the
  **disjunction** of `NLESS x y` and `NLESS y x`. Either suffices as a
  premise. As a conclusion neither direction can be selected without
  further evidence. Distinct E-class identifiers supply no such evidence.
- For ordinary named relations the compiler looks for a matching
  complementary symbol of the same arity. A missing complement can block
  a direction. `NONEGATE` suppresses contrapositive negation. Target
  support and simplification also affect the rules emitted.

For example, suppose `q(x)` is the full name of `x`. The contrapositive
of equality reflection for code order gives the source sequent

```text
NLESS q(x) q(y) |- NLESS x y, NLESS y x
```

Given also `LESS x y`, infer `NLESS y x`. A rule that always picked
the first conclusion would fail whenever `x` is strictly below `y`.
Prove the sequent and check each usable direction. Keep track of the
assignments for which the code hypotheses actually hold.

## A small interface to test

An E-graph represents a congruence on terms. Each E-class groups terms
already established equal. Try one external unary quotation function
on E-class identifiers, with the existing application and order tables.
The [semiset model](semiset-codes.md) interprets the handle by the set
of spellings recognized at that E-class. The implementation need not
materialize that set or allocate a binary quotation relation.

In the following equations `q(x) = Semiset.name x` in the ideal model.
Use `eval` for semiset evaluation, `qapp` for application followed by
saturation, `f x` for ordinary application, and `<=` for the appropriate
observation order. These laws have semantic witnesses in
[Semiset.lean](../Hstar/Oracle/Semiset.lean) and
[SemisetOperations.lean](../Hstar/Oracle/SemisetOperations.lean).

```text
eval(q(x)) = x
qapp(q(f), q(x)) = q(f x)
q(x) <= q(y)  iff  x = y
```

### What the laws determine

**Three sequents suffice for the ideal model.** In
[QuotationCharacterization.lean](../Hstar/Oracle/QuotationCharacterization.lean),
`Semiset.quotationLaws_iff` proves that a unary candidate `q` equals
the full name function exactly when it satisfies the following clauses.

```text
             |- eval(q(x)) <= x
q(x) <= q(y) |- x = y
             |- qapp(q(x), q(y)) <= q(x y)
```

Here `x` and `y` range over pure behaviors. Each `q(x)` must be a
packed set of syntax trees. Empty and mixed sets are permitted as
candidates. The theorem derives nonemptiness, soundness, coverage of
all spellings and equality in both computational laws. There is no
assumption that the candidate contains a particular seed.

The interpretation of `qapp` matters. For every pair of input spellings
it produces the **full name** of their application and joins all the
results. This is the fixed operation `applyPacked`, independent of the
candidate. By `qapp_packed` the finite comparison program implements
it on every represented pair of packed inputs. Defining quoted
application by returning the candidate handle for `x y` would make
the last rule automatic and invalidate the uniqueness argument.

**Proof idea.** Write `[t]` for the behavior of tree `t`.

1. An empty candidate value lies below every other one. Reflection
   would identify all behaviors. Thus every input has a spelling.
2. Evaluation bounds each spelling `t` in `q(x)` by `[t] <= x`. In
   particular, `q(BOT)` lies below the full name of bottom. If any
   `q(z)` contains that full name, reflection forces `z = BOT`.
3. For the reverse inequality, follow any successful finite observation
   of `x` through its argument list. For each argument choose a spelling
   from its candidate value. The application law puts the resulting
   tree in the next candidate. Induction on the remaining arguments
   gives success for this smaller argument, so monotonicity gives
   success for the original argument too.
4. At the empty observation, a failing spelling would denote bottom.
   Applying it to a spelling of the greatest behavior `TOP` puts the
   full name of bottom in `q(x TOP)`. Step 2 gives `x TOP = BOT`,
   contradicting success of the empty observation of `x`, which can be
   padded with `TOP`. This proves `QuotationLaws.exact_spelling`.
5. Apply a spelling of identity to a spelling of `x`. By step 4 their
   behaviors are exact, so the application rule inserts the entire
   name of `x` into `q(x)`.

**Countermodels.** Dropping reflection admits the constant empty
semiset (`empty_without_reflection`). Dropping application admits a
more deceptive example. Add the same fixed tree denoting bottom to
every full name. Evaluation remains exact because it joins in bottom.
Every behavior has another spelling distinct from the added tree, so
inclusion still forces equality. Yet identity now has a wrong spelling.
See `extra_seed`, `extra_eval`, `extra_flat`, `extra_ne_name` and
`extra_fails_application`. These examples establish independence of
two clauses. They leave the necessity of the evaluation bound open.

**An alternative with explicit syntax.** If free syntax is available,
[QuotationRules.lean](../Hstar/Oracle/QuotationRules.lean) gives a
second characterization (`names_iff`). Let `atom(t)` be a boxed free
code. The following two clauses determine the full name among packed
sets because the order test is exactly membership (`atom_le_iff`).

```text
                         |- atom(t) <= q([t])
atom(t) <= q(x)          |- [t] = x
```

**The partial specification.** By `represents_iff_consumers`, agreement
with the full name for every extensional consumer characterizes exactly
the nonempty sound samples. The single test of consuming the sample
with `expand` already suffices (`represents_iff_expand`). This is a
semantic test using the full oracle. For an incremental prover the
cheaper proof obligation is to exhibit one spelling and maintain
soundness under each insertion and merge. See
[representative independence](semiset-codes.md#when-one-representative-suffices).

For partial E-classes, require a successful lookup for evaluation and
a known application entry for quoted application. Use
`EGraph.quotedApp_spec` to reuse that entry. The result handle can
still omit equivalent spellings. Prove rules about these views separately
from the ideal equations. In particular, equal behavior need not imply
that two handles have already merged. Quotation is external because
`Semiset.not_monotone_name` rules out monotonicity in the quoted value.
Do not bracket-abstract through this external function as though it
were an ordinary combinator.

## Fusion candidates for QLESS

Let `L(a,m)` be the verdict of comparing pure behavior `a` with the
result of running pure program `m` on the completed comparison oracle
`QLESS`. This is `Semiset.compareCode` on their full names. Keep the
left side pure. [QLess.lean](../Hstar/Oracle/QLess.lean) proves
`unstratifiedStep_ne` for the variant allowing oracle calls on both sides.

Write `I` for identity (success), `BOT` for the least behavior (failure),
`TOP` for the greatest behavior, `K b` for the constant program returning
`b`, and `join` for least upper bound. On the two verdicts, application
implements conjunction (`and`). The following laws guide rule selection.

```text
L(BOT,m) = I
L(a,K TOP) = I
L(a,K a) = I
LESS a b   iff  L(a,K b) = I
NLESS a b  iff  L(a,K b) = BOT
L(join(a,b),m) = and(L(a,m), L(b,m))
LESS a b, L(b,m) = I |- L(a,m) = I
```

Pure reflection follows from `QLess.QLESS_const`.
[QLessFusion.lean](../Hstar/Oracle/QLessFusion.lean) defines
`test R a m` for a table `R`, pure behavior `a` and oracle term `m`.
It compares `a` to the meaning of `m` at `R`. By `test_step` a lookup
of the corresponding query uses **the next table** `step R`.
At the least fixed point `test_true` identifies the test with an
ordinary query. Soundness of a partial table alone does not license
replacing that next table by the current one.

- `test_bot`, `test_const`, `test_join_left` and `test_anti` give
  the bottom, constant, left join and order laws above.
- `nested_query` eliminates the outer query in a comparison of `I`
  with another query. In the more general `test_verdict` the inner
  term only needs to return one of the two verdicts. A term returning
  `TOP` on malformed inputs would need a guard.
- `test_and` and `test_or` extend the elimination to application
  and join of two verdicts. The verdict hypotheses matter.
  `right_join_counterexample` uses the incomparable free codes of
  the primitive combinators `S` and `K`. Their join lies below the
  join of the two constant results but below neither result alone.

An E-graph can propagate in several directions. For AffineStore, look
for a directed rewrite that removes a query or a constructor, preserves
the specified observations and avoids duplicating work. A law proved
only for closed pure arguments needs a separate justification for
open reducer terms. A timeout, a missing application and an unanswered
query must all remain distinct from a proof of failure.

## How to compare candidate bases

1. Write down target sequents before selecting axioms. Include positive
   and negative reflection, application, composition, nested queries
   and tests that must remain undecided with inadequate evidence.
2. Prove semantic validity in Lean, recording the model, guards and
   quantifiers. Check contrapositives and any abstractions. Seek small
   countermodels to stronger versions. To show a rule is independent,
   satisfy the remaining basis while falsifying that rule.
3. Compare the consequences derivable from each basis on the same
   inputs. Count new functions and relations, free variables per rule,
   generated directions, intermediate applications and unconditional
   term creation. Prefer at most two free variables and avoid new binary
   tables. A curried constant still costs application entries.
4. For an unconditional `EQUAL` or `LESS` fact with ordinary combinator
   variables, consider `ABSTRACT`. It produces one bracket abstraction
   per variable, each with one fewer free variable. Check the resulting
   rules individually. Adding a guard can lose automatic ground facts
   and equation export. Compare compiled consequences as well as arity.
5. Leave actual performance claims to downstream measurements. Compare
   unresolved ordered pairs, useful merges, application entries, peak
   memory and reduction work at a fixed workload. Keep a small failing
   example whenever a change breaks soundness or loses a derivation.

## Companion sources

Paths below are relative to the sibling checkout `../pomagma-private`.
The compiler details above describe the inspected implementation.

- `doc/query_compiler_design.md`, especially “Logic Programming Language”,
  and `pomagma/compiler/{sequents,expressions,completion,sugar}.py` for
  normalization, partial negation, simplification and abstraction.
- `pomagma/theory/{a,types}.theory` for precedents. Compare the direct
  generators with the earlier certificates in the December 6, 2026 entry
  of `doc/debugging_incompleteness.md`.
- `doc/debugging_inconsistency.md` for regressions involving finite
  reduction budgets, deferred joins and the orientation of recursion.
