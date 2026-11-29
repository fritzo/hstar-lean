# Extending Pomagma's Lean coverage

The coverage metric counts distinct parsed facts and sequents from each
`pomagma/theory/*.theory` file that Lean proves and the axiom checker
accepts. The lambda-calculus rules quantify over concrete contextual
`Hstar.Observation.Behavior` values. The group rules use a separate
group interpretation. The test exercises the source parser and Lean
translation. Compiler lowering and execution in the C++ engine are
separate verification tasks.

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
   imported publicly by `Hstar.PomagmaRules`. The verifier imports that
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

In Hstar, build `Hstar.PomagmaRules`, replay the proof modules with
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
`Rules.lean` brings that to 381 passed and 3 failed at the same budget.
It removes the looping simplifier diagnostic for the rolling law and
the A, NUM, and NUUM recursive definitions. Every remaining sequent is
in `sk.theory`.

| Remaining source sequent | Proof obligation |
| --- | --- |
| `EQUAL y SUBS I y \|- EQUAL y Y` | Operational leastness gives `Y ≤ y`. Uniqueness needs the reverse comparison from the single source hypothesis, or a counterexample. |
| `EQUAL APP APP W I SUBS I APP B K BOT` | Establish divergence of the self-application of `λu. u (B K u)`. The argument grows during reduction. A finite-observation invariant can account for the steps. |
| `EQUAL Y APP COMP APP S I APP W I COMP APP S I APP W I` | Prove the operational leastness of the Turing combinator. A contraction lemma for bounded successful observations can follow the pattern of `Within.fixed_contract`. |
