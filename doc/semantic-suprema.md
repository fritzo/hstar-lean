# Semantic tests and suprema

All results below are in `Hstar.Observation.Completion`. Application,
pairing, order and suprema are those of the
[completed observation model](completed-observations.md). A pure witness
means one finite closed SKJ behavior. No new primitive or axiom is assumed.

## Two operations worth distinguishing

Fix a pure SKJ program `F`. Take `S` to be the set of **all completed
Church pairs**, or the whole completion. Define

```text
R_F(X) = sup { y in S | F y <= X }
Z_F    = R_F(BOT)
W_F    = least X such that for every y in S, F y <= X implies y <= X.
```

For pairs, these operations retain one shared choice of both fields.
Their definitions use no presentation of programs, numerals or states.

* [ZeroFiber](../Hstar/Oracle/ZeroFiber.lean), `zeroFiber_nondefinable`.
  For some finite F, the single downward closed equation `F y = BOT`
  selects a supremum Z_F with positive observations recognizing the
  complement of SKJ convergence. No pure SKJ behavior equals Z_F.
* [InductiveSup](../Hstar/Oracle/InductiveSup.lean), `inductiveSup_hard`.
  For some finite F, W_F has positive observations that are
  hard for every lightface coanalytic predicate under primitive
  recursive reductions. No pure SKJ behavior
  equals it. Each theorem supplies its own F, uniformly for
  **every** S containing all completed pairs.
* `inductiveSup_eq` proves W_F = R_F(W_F). The operator R_F is monotone
  in X. Its least pre-fixed point W_F is the infimum of all bounds
  satisfying the rule. `inductivePairs_eq` gives
  an exact, nonrecursive description as a paired supremum by testing
  the premise against every such bound.
* `no_uniform_rule`. Neither F ↦ Z_F nor F ↦ W_F is application of a
  completed element, even on pure F. Increasing F from BOT to TOP takes
  the output from a bound containing every pair to BOT. In particular,
  admitting one fixed W_F as a constant differs from providing an
  internal operation taking an arbitrary F.

This suggests a semantic induction rule for specifying individual
constants. Existing `A`, `V` and `P` still apply to those constants.
For example, [CompletedClosure](../Hstar/Oracle/CompletedClosure.lean)
proves `closure_le` for arbitrary completed operands and
`intersection_apply` gives `P a b = V (a join b)`. No operational
implementation of the new infinitary rule is claimed.

### How the hardness proof handles arbitrary inputs

[Oracle/Cuts](../Hstar/Oracle/Cuts.lean) constructs a growing chain
L_n and a decreasing chain U_n. At Scott numeral i they return I for
i <= n and n <= i respectively, and BOT otherwise. Applying both tests
at the same i recovers the common boundary. In particular neither field
alone has the order of a flat sequence. Their **pairs are jointly
distinguishable**. The hardness proof uses this fact and an effective
graph. It does not establish hardness under a ban on every internally
recoverable discrete family, or give a parameter-free analogue of A.

Write t_n for this pair and P_n for its pure consumer, with
`t_m P_n = I` for m = n and BOT otherwise. For a computable predecessor
relation, a pure program forms

```text
children(n) = sup { t_i | i is a child of n }
F y         = sup_n SEMI (y P_n) (children(n)).
```

Both suprema here use the verified SKJ row enumerator. The program uses
no comparison oracle. At t_n it emits precisely the required children.
On arbitrary pure y, any nonbottom response to P_n forces **all** those
children below F y, since SEMI is extensive and its only nonbottom
values are I and TOP. For completed y the proof passes through pure
lower approximations. Application to a fixed consumer preserves the
join in function position. Thus extra witnesses, even ones with several
successful probes, cannot give false positives. In particular,
`Cuts.ruleStep_probe` proves

```text
R_F(X) P_n != BOT   iff   every child i of n satisfies t_i <= X.
```

At BOT this recognizes leaves. Use finite convergence certificates as
children to obtain Z_F. For W_F, accessibility induction proves inclusion
of each accessible t_n. Conversely the join of all pure behaviors
passing only accessible probes satisfies the rule, so bounds W_F.
This is `Cuts.inductive_probe`. The proof of hardness instantiates the
repository's effective well-founded-tree normal form with an already
proved complete coanalytic predicate. The comparison table enters as
a source of reductions in the proof, never as an argument to F.

The original proof used nonbottom tests. The stronger
`Cuts.inductive_exact` now gives exact I/BOT answers on the same probes.
See [Semantic induction](semantic-induction.md) for the proof, the additive
BOOX realization and the matching upper bound. Independently,
[Accessible](../Hstar/Oracle/Accessible.lean) gives the narrower
`Dynamics.accessible`, the join of the accessible vertices of two
synchronously advanced fields with a pure edge test. See `Cuts.observe`
and `accessible_hard`. This version explicitly restricts the candidate
pairs to the orbit.

## O1. Verdicts versus equality

[Semantic](../Hstar/Oracle/Semantic.lean) proves `no_divergence` and
`no_totality` for every completed oracle and every fixed completed c,
even if e must be pure. The requested verdict is I on success and BOT
on failure. Divergence already reverses the order of the two constant
evaluators returning BOT and I. For totality the row enumerator supplies
a pure total limit of pure finite prefixes. Every prefix misses a row,
and directed continuity transports their common BOT verdict to the
limit. `no_totality_below_identity` even allows failure outputs outside
the downset of I, including TOP. The proof needs neither compactness of
I nor a representation by arbitrary step functions.

There are two precise relaxations in
[LimitTest](../Hstar/Oracle/LimitTest.lean).

* `divergence_apply` returns I on divergence and TOP on convergence via
  `I join DIV (e c)`. This uses the error value of SEMI.
* `test_eq_identity_iff` works on arbitrary completed e and c when every
  numerical result is I or BOT. A pure program returns a value **equal**
  to I exactly on totality. For every passing prefix of length n it
  emits the transformer that replaces the next argument by BOT. All
  these transformers lie below I. Their join equals I because an
  erasure can be placed after any finite successful computation, including
  its TOP padding. A bounded family fails on a sufficiently long stack
  of identities. Equality with the limit is an external judgment.
  The failing values need not belong to SEMI.

## O2. What a box remembers

[Compact](../Hstar/Oracle/Compact.lean) proves `isCompactElement_iff_bot`
using Mathlib compactness. Delay the directed cover of TOP by m ignored
arguments. Its join is still TOP. A nonbottom pure behavior reaches TOP
after some m TOP arguments. No member of the corresponding delayed cover
can dominate it, since after those arguments each stage is still strictly
below TOP. Every nonbottom completed value covers such a pure behavior.
Thus even the singletons of BOT and TOP have identical compact downsets
and distinct boxed joins (`compact_downset_counterexample`).

The valid replacement `boxes_eq_below` takes all **pure** lower bounds
of individual members. This suffices by directed density and monotonicity.
Purity alone gives no effective enumeration of the selected witnesses.

[Streams](../Hstar/Oracle/Streams.lean) settles two readings of the
Boolean example. For each Boolean sequence use the directed limit of
its finite Scott case trees with BOT beyond the prefix. `stream_num`
verifies every row. `boxes_stream` and `tables_eq_partial` identify
their boxed join with all finite tables, allowing holes. Each such
table has a total extension. `streamTerm_eq` verifies the finite
generator that starts with the box of BOT and recursively prepends
either Boolean to a shared table.

If totality constrains only numeral applications, `tables_lt_total`
gives a strict inequality. The constant true function passes every
numerical test and returns true on BOT. Every finite Scott table is
strict. A consumer applying its witness to BOT therefore separates the
two semisets. Definability of this larger family is a separate question.

## O3. The two proposed examples

[Coupled](../Hstar/Oracle/Coupled.lean) proves `A_eq_exact`. Every
width in the existing basis is already exact, and exact pairs are
admissible. Consequently the completed supremum is A itself.

For `SUBS p q x = p x (q x)`, `disjointTerm_eq` realizes D as

```text
A (fun r s => pair (K r) (K (s BOT))).
```

Admissibility gives `r (s BOT) = BOT`. Conversely a disjoint pair is
dominated by the constant functions returning p TOP and q TOP. The
admissible choice `r = p TOP`, `s = K (q TOP)` produces those constants.
This uses the specified completed supremum throughout. Downward closure
alone would not prove effective enumerability, as Z_F shows.

## Review

```sh
lake test
export LEAN_NUM_THREADS=4
for m in ZeroFiber Streams LimitTest; do
  lake env leanchecker --fresh Hstar.Oracle.$m || exit 1
done
```

These three import trees cover the new modules. The section
“Semantic tests and suprema” in [Test/Headlines.lean](../Test/Headlines.lean)
pins the statements and axiom dependencies.
