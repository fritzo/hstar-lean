# Extending Pomagma's Lean coverage

The coverage metric counts distinct parsed facts and sequents from each
`pomagma/theory/*.theory` file that Lean proves and the axiom checker
accepts. The rules quantify over concrete contextual
`Hstar.Observation.Behavior` values. The test exercises the source parser
and Lean translation. Compiler lowering and execution in the C++ engine
are separate verification tasks.

## Measure a baseline

Record both checkout revisions and use matching `lean-toolchain` pins.
From the Pomagma checkout, activate its Python environment and direct
the test to the Hstar checkout you are editing.

```sh
source env.sh
make lean-test HSTAR_LEAN=/absolute/path/to/hstar-lean > /tmp/pomagma-lean-before.log 2>&1
```

The test writes `lean/PomagmaVerify/Generated.lean`, updates the local
Lake dependency configuration, and builds `PomagmaVerify.Rules`. If the
sibling checkout is read-only, use a disposable Pomagma copy with the
same `Makefile`, `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`,
`pomagma/` and `lean/PomagmaVerify/{Rules,Axioms}.lean`. Reuse its Python
environment via `PATH` and seed the copy's `.lake/packages` from a
matching cache. On macOS a clone copy with `cp -cR` can avoid duplicating
the cached files. Point `HSTAR_LEAN` at the live Hstar checkout in either
case. A nonzero exit with passed and failed counts is the normal baseline
while sequents remain open. An unchecked count calls for diagnosing setup
or an interrupted Lean run before comparing coverage.

## Translate an individual failure into proof work

1. Find the sequent comment and its `#check_source_rule` in
   `lean/PomagmaVerify/Generated.lean`. The declaration's ID hashes the
   source filename and sequent. Use the generated proposition to track
   argument order, hypotheses, and the exact disjunction. `NLESS` is a
   negated comparison. It cannot follow from an absent database fact.
2. Copy the proposition into a small scratch file with the same import
   and namespace opens. First try applying the existing theorem by name.
   Compare the result to `verify_rule`. The generator uses
   `Behavior.app`, expanded CB/CC/CS/WB, and named applications such as
   `box`. A theorem stated with `Algebra.app`, `Algebra.pair`, or
   a named cast helper can be mathematically identical while search
   misses it. Explicitly check the bridge and keep it in a module
   imported publicly by `Hstar.Pomagma.Rules`. The verifier imports that
   entry point and a few focused modules, so a theorem visible under
   `import Hstar` can still be out of the verifier's search scope.
   Keep intentional re-exports for downstream proof search with
   `-- shake: keep`, since Lake checks uses inside the Hstar repository.
3. For binder definitions, check the bracket-abstracted callback on
   its arguments with `b_eval`, `subs_apply`, `tran_apply`,
   `comp_apply`, and the relevant transport law. For A inequalities,
   use `aConstructor_head_le_iff` with a shared admissible pair.
   For A's recursive source equations, compare the compiled operator
   with `ASimpleIdentity.operator` and reuse `aConstructor_eq_fixed`.
   For range rules, start from the existing case theorem and check the
   source ordering of the disjuncts. For divergence rules, establish a
   concrete loop or an invariant of the bottom-based unfoldings.
4. Run the scratch obligation with `verify_rule` and the audit command
   intact. To iterate on a family, copy its generated commands plus the
   file header and closing namespace into a scratch module. From
   Pomagma, run the following commands with the same Hstar path.

```sh
lake -K hstarDir=/absolute/path/to/hstar-lean build +PomagmaVerify.Rules
lake -K hstarDir=/absolute/path/to/hstar-lean env lean --json \
  -DmaxErrors=0 -DmaxHeartbeats=20000 -DwarningAsError=true -DautoImplicit=false \
  /tmp/PomagmaFocus.lean
```

The diagnostic `verified theory rule` means the proof and axiom audit
both passed. A failed tactic can also emit a secondary `sorryAx`
diagnostic when Lean attempts recovery. Read the tactic failure at the
same declaration before diagnosing an imported theorem's axioms.

## Validate the change

Run the full `make lean-test` again and compare the per-file failures at
the same heartbeat budget. A shared tactic change should be checked
across the inventory. For example, `fixed_comp` closes a rolling
fixed-point goal in one application. Adding it to a simplifier can keep
rotating the factors and prevent later proof search from running.

In Hstar, build `Hstar.Pomagma.Rules`, replay the proof modules with
`lake env leanchecker --fresh`, and pin important new statements and
their axiom lists through `scripts/headlines.py`. Regenerate
`doc/module-index.md` and run `lake test`. The checker accepts
`propext`, `Classical.choice`, and `Quot.sound`. A theorem about a different
model or with an extra premise needs its own scope statement.

The focused Hstar entry points are `ClosureLaws`, `PomagmaCombinators`,
`PomagmaBinder`, `PomagmaTypes`, and `PomagmaDivergence`. The original
rule-to-theorem mapping is in [the Pomagma rule audit](pomagma-rules.md).

## Coverage snapshot

With Pomagma at `320ff20e` and Hstar initially at `c4cb9b6`, the test
reported 254 passed and 130 failed. The Hstar proofs alone give 377
passed and 7 failed. The directed `fixed_comp` step in Pomagma's
`Rules.lean` brought that to 381 passed and 3 failed at the same budget.
It removed the looping simplifier diagnostic for the rolling law and
the A, NUM, and NUUM recursive definitions.

The three remaining `sk.theory` sequents have checked counterparts over
concrete `Behavior`, with no additional premises. The full audit reports
384 passed and 0 failed.

The `a.theory` unit rule
`LESS ABIND r s APP APP APP f r s I ABIND r s APP APP APP f r s COMP s r`
is checked by `aBind_identity_le_unit_source` in
[Pomagma/Unit.lean](../Hstar/Pomagma/Unit.lean). It transfers each trace
through `GenericABind.admissible_unit_observation`, the form of the open
unit law (N4) for admissible pairs of D. With it the audit reports 385
passed and 0 failed.

| Source sequent | Lean theorem in `Hstar.Observation.Behavior` |
| --- | --- |
| `EQUAL y SUBS I y \|- EQUAL y Y` | `eq_leastFixedPoint_of_eq_subs_identity` |
| `EQUAL APP APP W I SUBS I APP B K BOT` | `copy_subs_identity_b_k_eq_bot` |
| `EQUAL Y APP COMP APP S I APP W I COMP APP S I APP W I` | `leastFixedPoint_eq_turing` |
| `EQUAL APP Y CB I` | `leastFixedPoint_cb` |

The subsequent `types2.theory` overhaul and `a.theory` additions (`COMP A K = APP CI TOP`,
`COMP A B = APP CI TOP`, `APP A WB = TOP`) bring the combined audit to 548 passed and
0 failed; see [the generic type-rule notes](pomagma-types2.md).

For uniqueness, the equation gives both the lower bound by operational
leastness and an upper bound by every finite unfolding from TOP. A
finite Böhm readback inherits the upper bounds. Substituting a wide
Church tuple for the step function exposes the head arity and separates
each field. The first field is below a shorter unfolding. Every other
field is below the corresponding pending variable. To transfer a bound
on a forwarded argument from wide tuples to arbitrary behaviors, first
transfer it to TOP using one finite symbolic head exposure. A tuple as
wide as the exposed stack retains that observation. Monotonicity then
gives the bound at every step function. Induction on the finite readback
gives the reverse comparison with Y, consuming one unfolding at each
recursive field.
[FixedPointUniqueness.lean](../Hstar/FixedPointUniqueness.lean),
[TupleProbe.lean](../Hstar/TupleProbe.lean)

Obermeyer's dissertation, Section 2.2 and Theorem 5.3.6, points to
Barendregt's Lemma 6.5.3. The lemma identifies fixed-point combinators
with fixed points of `S I` in the classical calculus. The proof above
uses the observational order and finite readbacks of the nondeterministic
calculus formalized here.
[Barendregt, Section 6.5](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/LambdaCalculus/Barendregt1984TheLambdaCalculus.ItsSyntax%2BSemantics.RevisedEdition.pdf)

For divergence, keep both operands in the family obtained by iterating
`B K` from `S I (B K)`. Either the left operand discards a stack
argument, or it applies the right operand to one further delayed copy.
In both cases any hypothetical successful observation would have a
shorter one inside the family. For Turing's combinator, exposing the
recursive call in a successful observation also takes head steps. The
shared `guarded_le_prefixed` replay transfers those observations to
any prefixed point and proves leastness.
[Pomagma/Divergence.lean](../Hstar/Pomagma/Divergence.lean),
[Pomagma/FixedPoint.lean](../Hstar/Pomagma/FixedPoint.lean)

## Profiling proof search

Time `make lean-test` on the same checkouts and package cache before
and after changing the tactic. Keep the 20,000-heartbeat limit and
compare the audit counts as well as the wall and CPU times.
The scratch `lake env lean` command above also accepts
`-Dprofiler=true -Dprofiler.threshold=1000000000` for cumulative Lean
timings. To compare individual tactic branches, wrap each branch in a
temporary tactic that times `evalTactic` with `IO.monoNanosNow` and
reports in a `finally` block. This also measures failed attempts.

In the 384-entry audit, join preservation and MAAYBE fixedness searches
cost more than indexed library search. Run them only on matching goal
shapes. Direct tactics also handle assumptions, reflexivity, order
antisymmetry, and closedness before broader proof search. Running
`exact?` earlier can spend the heartbeat budget on order comparisons
that the cast range rules solve directly.

At Hstar `b7362e6` and Pomagma `ef5440c6`, sequential runs in the same
Pomagma checkout took 28.97 seconds before the tactic edit and 18.74
seconds after it. Both runs audited all 384 entries successfully.
