# Proof development workflow

## Establish the target

- Read `README.md`, `doc/proof-plan.md`, relevant recent `doc/advice.md`
  entries, and the target definitions. Find reusable results in
  `doc/modules.md` and the generated `doc/module-index.md`.
- State the exact Lean target, hypotheses, and semantic scope. Distinguish
  candidate completeness from definability, and a definable upper bound
  from equality with the specified completed supremum.
- Use the corrected V/P definitions in
  `../pomagma-private/pomagma/theory/closures.theory`; the dissertation and
  hstar-z3 contain a reversed-recursion bug. Sibling repositories provide
  mathematical context, not build dependencies.

## Make progress in short proof cycles

- Maintain a short dependency plan and one explicit next obligation.
  Prove independent waypoints; name open premises in conditional theorems.
- End each cycle with a checked lemma, precise obstruction, or informative
  failed case. Reassess after a commit's worth of work without a new
  constraint. Avoid special cases that do not reduce the main obligation.
- Test conjectures on small examples and actively seek counterexamples.
  Bounded search failure proves neither divergence nor impossibility;
  refuting one generator family does not refute definability.
- Use finite observations to organize infinitary arguments. Preserve one
  shared witness through duplicated variables and both pair fields.
  Nondeterministic Böhm trees require joins; arbitrary functions need not
  preserve joins in their arguments.
- Choose induction measures that survive generated syntax growth, such as
  rank combined with structural computation certificates. For enumeration
  routes, establish soundness and density before investing in an interpreter.

## Turn the argument into a checked construction

- Supply explicit finite witnesses and exact denotation theorems.
  Host computability is not a finite SKJ implementation. Certificates can
  separate synthesis/coverage from runtime validation.
- Prove parsers on every raw input, including rejection, and execution on
  all validated data. Compose these contracts through the existing compiler.
- Keep modules focused; reuse Mathlib and project interfaces. Isolate
  dependent casts in typed helper lemmas. Prefer modular equations over
  unfolding large compiled terms.
- Measure before optimizing: `scripts/build_times.sh` lists the slowest
  rebuilt modules, `scripts/profile.sh -t 500 Hstar.Module` lists slow
  declarations (elaboration and kernel), and `scripts/module_graph.py`
  reports depth, critical path, and redundant imports.
- Keep large compiled terms kernel-opaque behind equation lemmas (see
  `Term.aConstructor_def`); the kernel unfolds the highest definition first.
- Optimize when measured expansion obstructs progress. Existing tools include
  verified K/B/C/S abstraction, de Bruijn/kappa syntax, Scott encodings,
  compact descriptors, and lazy substitution. Preserve proved contracts.

## Verify, record, and commit

- Iterate with `lake build Hstar.ModuleName`; plain `lake env lean` does not
  rebuild imported modules. Keep warnings as errors; use no `sorry`, added
  calculus axioms, or unchecked shortcuts.
- Before committing run `lake test` (build, pinned headline statements and
  axioms, `lake shake` import check, generated module index); repair imports
  with `lake shake Hstar Search.Main --fix`. Add new headline theorems to
  `scripts/headlines.py` and regenerate `Test/Headlines.lean`. Import what a
  module uses directly; prefer private `import` unless downstream statements
  need the dependency.
- At milestones, run `lake build` and `lake env leanchecker Hstar.ModuleName`.
  For final theorems also run `lake env leanchecker --fresh Hstar.ModuleName`
  and inspect `#print axioms`. Report actual checks and dependencies;
  replay uses Lean's kernel, not an implementation-independent verifier.
- Work on main unless directed otherwise. Commit validated progress often,
  staging only task files and preserving other contributors' changes.
- Keep plans concise, archive logs, and update stale status claims. Provide
  exact theorem names and reproducible review commands; `doc/a-review.md`
  is an example.
- Ask focused questions when human intuition can change the route; continue
  independent work and give brief progress updates. Persist through
  milestones. Report conditional results and narrower semantic scope honestly.

## Notation

- **NEVER write these unicode characters, in any output: chat, docs, code,
  comments, or commit messages. The maintainer cannot read them.**
  - U+22A4 (down tack, the top symbol): write `TOP`.
  - U+20D7 (combining right arrow above, for vectors): write `zs` or
    `z1 ... zn`.
  - U+0304 (combining macron): write `xbar`.
- Never use combining marks to decorate a symbol. Check drafts for these
  characters before sending them.
