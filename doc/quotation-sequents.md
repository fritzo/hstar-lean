# Discovering sequents for quotation and comparison

The [three independent laws](#what-the-laws-determine) characterize ideal
quotation. For E-graph saturation use the [local guards](#local-rules-for-partial-quotation).
For term reduction start with [open fusion](#open-fusion). The proofs
establish soundness in the indicated models. Costs below count syntax
and lookups. Runtime performance requires separate measurement.

The [A combinator paper](../papers/acombinator/main.tex) separates a
semantic characterization from derived laws that make inference useful.
Try the same separation here. First give a model of the proposed
operations. Then ask which small collections of rules recover useful
consequences without searching through representatives. Soundness of
each rule, uniqueness of the model, completeness for a fragment and
performance of an implementation are four different claims.

## What counts as a rule

A **sequent** relates a list of antecedents to a list of succedents.
For example, with atomic statements `A`, `B`, `C` and `D`,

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
- A contrapositive direction requires an expressible complement for
  each atom it negates. If a relation has no such complement, omit
  directions requiring it.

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
`extra_fails_application`. The last countermodel, `independent_eval`,
establishes that **all three clauses are independent**.

To drop evaluation, give each behavior `x` a tag `T x = λy. y BOT x`.
Include every spelling of bottom and every spelling of `T x` in its
candidate name. The tag is distinct from bottom because it returns
`TOP` on `TOP`. Applying the tag to the second projection recovers
`x`, so inclusion of names forces equality. Yet every application
of two candidate spellings yields bottom, since `T y BOT = BOT`.
Even the full name of this result fits inside every candidate name.
Evaluation at bottom exposes the nonbottom tag. This countermodel
already contains all equivalent spellings of every included tree.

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

### Local rules for partial quotation

[PartialQuotation.lean](../Hstar/Oracle/PartialQuotation.lean) distinguishes
a fact about a pair of handles from a test on one pair of spellings.
For an E-class key `i`, let `V(i)` contain the trees resolving to `i`.
A key is live if it has a spelling. Let `R(t,u)` mean that the
partial comparison table contains the query on trees `t` and `u`.

| Target | Local evidence | Checked consequence |
| --- | --- | --- |
| Evaluate a handle | One spelling of `i` | Return `i` by `Index.eval_view`. |
| Reflect inclusion of views | The smaller view is live | The keys coincide by `Index.view_le_iff`. |
| Apply two handles | Existing application entry | Return the result handle by `EGraph.quotedApp_spec`. |
| Compare live handles | Both lookups exist and the result is the success key | `EGraph.compare_lookup` computes the verdict on represented views. |
| Redirect positive answers | Both argument keys redirect | `Index.hit_mono` preserves evidence, and `Index.hit_merge` is exact for pure merges at fixed table. |

For the comparison row, first apply the operator to the first handle,
then apply that result to the second handle. Only the final result must
equal the success key. Store this fact on the curried term. The
mathematical relation `Index.Hit` needs no separate binary table.
`EGraph.rows_sound` requires a witness for each positive entry. Missing
entries contribute bottom at this stage and do not certify failure.

**Why one lookup can suffice.** `compareCode_at` computes the existential
disjunction of `R(t,u)` over the input sets `V(i)` and `V(j)`, even for an incomplete
table. `Index.stable_iff` says that any single pair gives this same
answer exactly when the following two propagation directions hold
within the keys in question. Here `~=` means equality of live E-class
keys, with both spellings known.

```text
R(t,u), t ~= v |- R(v,u)
R(t,u), u ~= w |- R(t,w)
```

Keying facts by handles implements these directions by congruence
(`EGraph.stable_rows`). An implementation indexing raw spellings could
instead pool positive answers at merges. A sound singleton table can
miss an equivalent spelling (`sound_not_stable`). A fresh semantic
step always respects both directions (`Index.stable_step`), but a
full step can require infinitely many premises.

**Application guard.** The result handle covers every application tree
built from the two input views. If the quoted program also expands
these trees using `R`, the result view covers its output exactly when
every neighbor obtained by reciprocal constant comparisons also resolves
to the result key (`EGraph.qapp_view_le_iff`). This is an incremental
obligation on new equalities. With full saturation, even one live input
pair generates more spellings than any finite sound E-graph can include
in a view (`EGraph.applyPacked_not_le_view`). A handle can still stand
for the correct behavior and serve extensional consumers.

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
For the static 5-constructor Hybrid Literal-Huffman `CODE`
([HybridQLess.lean](../Hstar/Oracle/HybridQLess.lean) and
[CompletedHybridOracle.lean](../Hstar/Pomagma/CompletedHybridOracle.lean)),
`OLESS` and `QLESS` act directly on canonical codes (`CODE a = a`,
`TESTCODE a = I`) without an external unary `QUOTE` function or an
`SKJDEFINABLE` guard, proving `oless_true`, `oless_false`, `qless_true`,
`qless_false`, `qless_eq_oless`, and `qless_recheck`.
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

### Open fusion

[OpenFusion.lean](../Hstar/Oracle/OpenFusion.lean) checks the following
rules for the least comparison table. Write `C(a,m)` for comparing a
pure term `a` to an open oracle expression `m`. In the notation above
this is `L(a,m.abs)` after substituting the free variables of `m`.
Juxtaposition denotes application. An **answer** is either `I` or
`BOT`. Write `A(m)` here as shorthand for two existing premises,
`rawSemi m = m` and `LESS m I`. The first requires a semiboolean
and the second excludes `TOP`. Their conjunction is exact by
`QLess.isAnswer_iff`. There is no need to store a new predicate.

| Premises | Equation | Lean theorem under `QLess.Expr` |
| --- | --- | --- |
| `A(m)` | `C(I,m) = m` | `Safe.recheck`, `recheck_iff` |
| `A(m)` | `m m = m` | `Safe.app_self` |
| `A(m)`, `A(n)` | `join(m,m n) = m` | `Safe.absorb` |
| `A(m)`, `NLESS a BOT` | `C(a,m n) = m C(a,n)` | `Safe.guard`, `guard_iff` |
| `A(m)`, `A(n)` | `C(a,join(m,n)) = join(C(a,m),C(a,n))` | `Safe.split_right` |
| None | `C(join(a,b),m) = C(a,m) C(b,m)` | `split_left` |

**Which orientations to try first.** The first three contractions use
at most two variables and remove a query or repeated subterm. Guard
extraction specializes to the two-variable rule
`A(m) |- C(I,m n) = m C(I,n)`. Its payload `n` is arbitrary and occurs
once. For general `a`, nonbottom is necessary for this rule to hold
uniformly. With `a = m = BOT`, the left side passes and the right
side fails. The two splitting equations can create work. Prefer them
when both resulting queries already have entries or share their repeated
operand. The right split uses comparability of the two answers.

**Substitution.** Mark the variables known to be answers. A query
always returns an answer. Application and join preserve answers when
both inputs are answers. `Safe.sound` verifies these introduction rules.
`Safe.subst` and `EqUnder.subst` allow a marked variable to be replaced
by a certified expression and an unmarked variable by any expression.
`EqUnder.context` permits simultaneous rewrites at repeated occurrences,
including under nested comparisons. All occurrences use one substitution.
The left operands remain pure terms. The syntax constructs the quote of
the instantiated right program. The equations concern the comparison
result and do not identify its operands as free syntax trees.

**Verified reduction.** `fuse` computes one Boolean annotation per
subexpression. It uses marks for variables, leaves opaque literals
unmarked, and erases a comparison against literal identity when its
body is marked. For example, `C(I,join(C(a,m),C(b,n)))` reduces to
`join(C(a,m),C(b,n))` with no premises on `m` or `n`. By `fuse_spec`
the result preserves denotation and has at most as many explicit
comparisons. `fuse_idempotent` proves one pass suffices. The count
excludes queries hidden in literal oracle terms or later substitutions.

**Partial tables.** For a table `R`, the outer check at `step R` equals
the body at `R` exactly when that body returns an answer
(`QLess.check_step_iff`). At the empty table even the check of a
literal `I` is absent (`QLess.check_empty`). Same-stage contraction
can therefore change the evidence available at a partial table.

### Tree queries

[TreeRules.lean](../Hstar/Oracle/TreeRules.lean) applies to the
[compiled tree queries](../Hstar/Oracle/QLessTrees.lean). Let `T(i)` be
the answer for a node `i`. The child test must be realized by the
quoted program (`ComputesChild`). These reductions do not assume that
arbitrary occurrences of a recursive query are necessary premises.

| Evidence | Conclusion at the least table | Theorem in `QLess.Trees` |
| --- | --- | --- |
| All children of `i` are certified true | `T(i) = I` | `reduce` with the empty list |
| `j` is a child and every other child is certified true | `T(i) = T(j)` | `reduce` with one entry |
| `j` and `k` are children and every other child is certified true | `T(i) = T(j) T(k)` | `reduce` with two entries |
| A finite list contains `i` and every member has a child in the list | `T(i) = BOT` | `trapped_sound` |

Here `I` is identity and `BOT` is bottom. Application of these answers
implements conjunction. `reduce` builds a finite conjunction ending in
`I`. At partial tables `reduce_step` compares the parent at the next
round with its children at the current round. Coverage needs a proof,
even when the list is empty. For families with a decreasing parameter,
`QLess.induction_rule` permits a proof using previously known rows and
strictly smaller calls. Its one-step premise still quantifies over
all observations.

[Ranking certificates](ranking.md#applying-certificates-to-comparison)
give one way to discharge the decrease guard. Summarize each call by
the counters it decreases, those it cannot increase, and those it may
reset. A successful check authorizes induction once these summaries
cover all calls. An abstract cycle is grounds for rejection only if
the steps can actually be realized together.

**Finite computation.** Given a list of nodes, repeatedly remove every
node without a remaining child. After as many passes as the original
list length, `survivors_fixed` proves that the remaining list is stable.
For each survivor, this list witnesses `trapped`. Extra children outside
the list cannot invalidate the witness. If the original list contains
every child of every member, `finite_verdict` proves the converse too.
Each removed node has answer `I`. No binary relation needs to be stored
if the child test is available on demand.

For example, take the edges `0 → 1 → 2`, `3 → 2`, `3 → 4` and `4 → 4`,
with arrows from parent to child. Starting with all five nodes leaves
`[3, 4]`. Starting with `[3]` leaves nothing, yet `T(3) = BOT`. The
second list fails the coverage hypothesis. A missing child in a partial
E-graph cannot justify a leaf rule.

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
   variables, try bracket abstraction over each variable in turn.
   Each resulting rule has one fewer free variable. Check the resulting
   rules individually. Adding a guard can lose automatic ground facts
   and equation export. Compare compiled consequences as well as arity.
5. Leave actual performance claims to downstream measurements. Compare
   unresolved ordered pairs, useful merges, application entries, peak
   memory and reduction work at a fixed workload. Keep a small failing
   example whenever a change breaks soundness or loses a derivation.
