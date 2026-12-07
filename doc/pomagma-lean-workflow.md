# Extending Pomagma's Lean coverage

`make lean-test` in [Pomagma](https://github.com/fritzo/pomagma) (a Horn-rule
based forward-chaining theorem prover) parses every `pomagma/theory/*.theory`
file, translates each distinct fact and sequent into a proposition over
`Hstar.Observation.Behavior`, checks the proof, and audits its axioms
(`propext`, `Classical.choice`, `Quot.sound` only). Compiler lowering and C++
execution are separate verification tasks.

## Measure a baseline

Keep `lean-toolchain` aligned between `hstar-lean` and Pomagma. From
the Pomagma checkout:

```sh
source env.sh
make lean-test HSTAR_LEAN=/absolute/path/to/hstar-lean
```

This writes `lean/PomagmaVerify/Generated.lean`, builds `PomagmaVerify.Rules`,
and reports passed and failed counts per `.theory` file.

## Prove a failing sequent

1. Find the sequent comment and `#check_source_rule` in
   `lean/PomagmaVerify/Generated.lean`. Note exact argument order, hypotheses,
   and disjunction order. `NLESS` is a negated comparison (`¬ (x ≤ y)`).
2. Copy the proposition into a scratch file with the same import and `open`
   lines. Check whether an existing theorem already proves it up to spelling
   (`Behavior.app` vs `Algebra.app`, `Algebra.pair`, expanded `CB`/`CC`/`CS`/`WB`,
   or named cast helpers).
3. Put reusable mathematics in the appropriate `Hstar/` module and only put
   source-theory statement bridges in `Hstar/Pomagma/` (`Binder.lean`,
   `Types.lean`, `Rules.lean`, `GenericTypes.lean`), imported publicly by
   `Hstar.Pomagma.Rules` (with `-- shake: keep` when needed only for downstream
   proof search).
4. Iterate quickly on a scratch file from the Pomagma checkout:

```sh
lake -K hstarDir=/absolute/path/to/hstar-lean build +PomagmaVerify.Rules
lake -K hstarDir=/absolute/path/to/hstar-lean env lean --json \
  -DmaxErrors=0 -DmaxHeartbeats=20000 -DwarningAsError=true -DautoImplicit=false \
  /tmp/PomagmaFocus.lean
```

The diagnostic `verified theory rule` means both the proof and the axiom audit
passed. If a tactic fails, Lean may also emit a secondary `sorryAx` diagnostic
during error recovery — fix the tactic failure first.

## Validate

1. Re-run `make lean-test` from Pomagma at the default 20,000-heartbeat
   budget.
2. In `hstar-lean`, run `lake test` (builds all targets, checks `Test/Headlines.lean`,
   runs environment linters, `lake shake`, and `module_index.py --check`).
   At milestones, replay changed modules with `lake env leanchecker --fresh`.

## Profiling proof search

To find slow rules or tactic branches, run Lean on `Generated.lean` (or a
scratch subset) with `-Dprofiler=true -Dprofiler.threshold=1000000000`. Guard
expensive tactic branches in `PomagmaVerify/Rules.lean` with `guard_target` so
they only run on matching goal shapes; keep fast direct steps (assumptions,
reflexivity, monotonicity, guarded cast rules) ahead of `exact?`.
