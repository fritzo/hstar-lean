# SEMI proof review checkpoint

Historical checkpoint: A was subsequently proved at `f88067c`; see the
[A review guide](a-review.md). The status statements below describe the
SEMI milestone on 2026-10-29.

Prepared on 2026-10-29. **SEMI definability is proved; A definability remains
open.** The proof milestone is `b6733c1`. The mathematical/code review range
for this continuation is `a21a443..b6733c1`; the following documentation
commit updates the review entry points and current status.

## Exact result

`Hstar.Observation.Behavior.semi_definable` proves the existence of a finite
closed SKJ term t such that

```text
I ≤ t,
t ∘ t = t,
t x = x  iff  x = BOT or x = I or x = TOP.
```

Here terms are interpreted in `Observation.Behavior`, the concrete H*
solvability quotient already developed in this project. The witness is the
original `Term.semiCandidate`, using corrected V and the existing generated
family. No additional seed or A completeness hypothesis is used.

The stronger behavioral classification is

| Input x | SEMI x |
| --- | --- |
| BOT | BOT |
| x ≠ BOT and x ≤ I | I |
| x ≰ I | TOP |

The last line is the newly completed separation theorem. Independent
repair supplies the middle line. The result also discharges the conditional
local A theorem: `wideSemiContinuation` is the greatest admissible section
of evaluation at I (`evalAt_identity_greatest_section`).

## Suggested review order

1. Read `Hstar/Semi.lean` for the final statements, finite witness, and
   dependencies. Read [the proof overview](semi-separation.md) and
   [the extraction invariant](semi-extraction.md) alongside it.
2. Read `Eta/Compare.lean` and the scoped renaming/weight facts in
   `Bohm/Rename.lean`. Successful comparison is sound under every environment.
   Lambdas extend the pending argument list, kappas introduce an unused
   binder, and joins require both branches to succeed.
3. Read `TypeClashes.lean` and `Eta/Errors.lean`. Exact generated assignments
   produce TOP for mismatching right-spine fingerprints; all finite error
   patterns have finite SKJ definitions and generated clashes. Atom/arrow
   clashes allow repeated occurrences of the compared atom inside the arrow.
4. Read `ProbeTags.lean` and `Eta/Scope.lean`. Finite full binary types use
   Boolean-path leaf names. The scope invariant retains variable identity
   and permits both adding a binder and descending into an argument.
5. Read `Eta/Decoration.lean` and `Eta/Extraction.lean`. The central theorem is
   `eta_failure_extract`; its closed consequence is
   `bohm_not_le_identity_clash`. The latter supplies the existing premise of
   `Semi/Separation.lean::semi_raise_of_bohm_clashes`.
6. For the foundations, read `Semi/Repair.lean` for the independent repair
   half, `Bohm/Cover.lean` for observational finite-tree density, and
   `GeneratedPairs.lean` / `Semi/Candidate.lean` for the finite witness and
   generated-pair soundness.

The main point to inspect in extraction is the quantifier order:

```text
∃ exact generated assignment ρ and finite error E, ∀ environment env, ...
```

Different occurrences of one variable cannot choose their probes
independently. The finite type-height budget `(N + 2) * fuel` is sufficient
for every decomposition in the source-weight induction. At a matching
head, exactness cancels wrappers; a failed child is retained and the other
arguments are bounded below by BOT. Joins use monotonicity to retain a
failed branch. There is no assumption of argument-wise distributivity,
compactness of finite syntax, or deterministic Böhm trees.

## Checks and reproduction

`lake build` passes (741 jobs). Independent `leanchecker` runs pass for
`Hstar.Bohm.Rename`, `Hstar.Eta.Compare`, `Hstar.TypeClashes`,
`Hstar.ProbeTags`, `Hstar.Eta.Scope`, `Hstar.Eta.Errors`,
`Hstar.Eta.Decoration`, `Hstar.Eta.Extraction`, `Hstar.Semi.Separation`, and
`Hstar.Semi`.

The final theorem and the main intermediate theorems were inspected with
`#print axioms`; their dependencies are exactly `propext`,
`Classical.choice`, and `Quot.sound`. There are no placeholder proofs or
added calculus axioms. Reproduce the main checks with:

```sh
lake build
lake env leanchecker Hstar.Semi
lake env lean --stdin <<'LEAN'
import Hstar
#check Hstar.Observation.Behavior.semi_definable
#print axioms Hstar.Observation.Behavior.semi_definable
LEAN
```

## Remaining A obligation and semantic scope

The generated aggregate is proved below A in the completed observation
order. The unresolved converse for the original candidate is

```text
∀ r s, r ∘ s ≤ I → ⟨r,s⟩ ≤ generatedPairs.
```

`Completion.ADefinable` states the completed-order target;
`ADefinable_of_generated_complete` remains conditional on this converse.
SEMI separation does not reconstruct arbitrary admissible finite pairs or
solve their join-amalgamation case. See
[the pair decomposition analysis](pair-decomposition.md) and
[the generator counterexample](generator-counterexample.md). The latter
refutes literal generation of an admissible continuation pair, not coverage
by the generated supremum. A revised generator family or a different finite
definition strategy remains within scope.

The SEMI result is in the concrete H* quotient. Application has not been
extended to arbitrary elements of the observation completion, and no
identification with a specified Scott/D∞ model is claimed. See
[the completion scope](completed-observations.md).
