# Proof development workflow

## Establish the target

- For work on foundations, Lean translation or self-hosting, start with
  `doc/ethos.md`. Keep it a one- or two-page overview. When goals, constraints
  or prospects change, replace stale claims in place. Keep history in Git
  and link to focused notes for technical details.
- Read `README.md`, `doc/todo.md`, and target definitions; run
  `python3 scripts/module_index.py` to generate a local module index.
- State the exact Lean target, hypotheses, and semantic scope. Distinguish
  candidate completeness from definability, and a definable upper bound
  from equality with the specified completed supremum.
- Use the corrected V/P definitions in `Hstar/DefinableClosure.lean` and
  `Hstar/TypeIntersection.lean`; the dissertation and hstar-z3 contain a
  reversed-recursion bug.

## Make progress in small steps

- Keep a short lemma plan; name the next lemma. Prove independent lemmas;
  state open assumptions as hypotheses.
- End each step with a checked lemma, obstruction, or counterexample.
  Otherwise reconsider the proof strategy. Avoid special cases that do not
  reduce the main theorem.
- Test conjectures on small examples and actively seek counterexamples.
  Bounded search failure proves neither divergence nor impossibility;
  refuting one family of terms does not refute definability.
- Use finite observations to organize infinitary arguments. Preserve one
  shared witness through duplicated variables and both pair fields.
  Nondeterministic Böhm trees require joins; arbitrary functions need not
  preserve joins in their arguments.
- Choose induction measures that survive generated syntax growth, such as
  rank combined with structural computation certificates. For enumeration
  proofs, establish soundness and density before investing in an interpreter.

## Turn the argument into a checked construction

- Supply explicit finite witnesses and exact denotation theorems.
  Host computability is not a finite SKJ implementation. Certificates can
  separate search from checking.
- Prove parsers on every raw input, including rejection, and execution on
  all validated data. Compose these specs through the existing compiler.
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
  compact descriptors, and lazy substitution. Preserve proved specs.

## Verify, record, and commit

- This repository is public. Review the staged diff and commit message
  for private project names, source paths, implementation identifiers
  and internal document references. Describe the mathematical operation
  or cite a public source instead. Check for likely leaks with
  `git diff --cached -G '([A-Z][[:alnum:]]*Store|[-]private/|[.](cpp|hpp)\b)'`
  and review any matches before committing.
- Iterate with `lake build Hstar.ModuleName`; plain `lake env lean` does not
  rebuild imported modules. Keep warnings as errors; use no `sorry`, added
  calculus axioms, or unchecked shortcuts.
- Before committing run `lake test` (builds with Mathlib style linters,
  pinned headlines, `Test/Lint.lean`, and `lake shake`); repair imports
  with `lake shake --force Hstar.Mod --fix`. Pin new headlines with
  `python3 scripts/headlines.py --add --module Hstar.Mod thm`. Import what a
  module uses directly; prefer private `import` unless downstream statements
  need the dependency.
- For fast kernel replay on a module, run `lake env leanchecker Hstar.Mod`
  (leave slow `--fresh` replays to CI / paper releases; `Test/Headlines/`
  already pins `#print axioms`).
- Work on main unless directed otherwise. Commit validated progress often,
  staging only task files and preserving other contributors' changes.
- Keep plans concise, archive logs, and update stale status claims. Provide
  exact theorem names and reproducible review commands; `doc/a-review.md`
  is an example.
- Ask focused questions when human intuition can change the strategy; continue
  independent work and give brief progress updates. Persist through
  milestones. Report conditional results and narrower semantic scope honestly.

## Documentation

- Use inverted pyramid communication style. Start each document and each section with a short concise summary sentence.
- Avoid these raw unicode characters in plain text, Lean code, comments,
  docs, and commit messages (in LaTeX math, `\top`, `\vec{z}`, and
  `\bar{x}` are fine):
  - U+22A4 (down tack, the top symbol): write `TOP`.
  - U+20D7 (combining right arrow above, for vectors): write `zs` or
    `z1 ... zn`.
  - U+0304 (combining macron): write `xbar`.
- Avoid combining marks on symbols in plain text and code.
- Use standard math/Lean terms; no coined jargon.
