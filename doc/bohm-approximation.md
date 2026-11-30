# Observational Böhm approximation

The approximation theorem is now proved. Every successful observation of a
closed code is retained by a finite normal Böhm tree below that code:

```text
Converges C[t] →
  ∃ b : Bohm 0, denote b ≤ ofCode t ∧ Converges C[compile b].
```

`Bohm/Cover.lean::context_bohm_approx` exports this theorem without an
approximation hypothesis. `bohm_density` says these finite approximants
determine the observational order. Finite joins are permitted at every
tree node; the proof does not assume deterministic Böhm trees.

## The proof's critical device

The index in `FiniteDemand.lean::Demand` measures the **source computation**,
never the compiled replacement's runtime. For source code t and replacement
behavior u, `Demand n t u` is defined recursively:

```text
Demand 0 t u = True
Demand (n+1) t u =
  Demand n t u, together with:
  for all stacks xs, ys related pointwise by Demand n,
    Within (n+1) t xs → applyList u ys = TOP.
```

Thus replacement arguments may themselves be approximants. The target
conclusion is semantic TOP, which can require more head steps to compile
and observe than the source. No induction is performed on that new runtime.

`Demand.app` proves compatibility with application at the same index.
`Demand.refl` proves `Demand n t (ofCode t)` for every code t. Its S case
duplicates the related argument; its J cases use the relevant join branch.
These are the interaction lemmas needed to preserve simultaneous demands.

## Finite head exploration

`BoundedHead.lean::headExplore` explores every symbolic head path to a
variable or TOP within a finite budget. J contributes both branches. Every
returned result has a checked `HeadExposure`, so the readback is below the
original term uniformly over environments.

The explorer uses a prefix of `3*n` fresh symbolic arguments for source fuel
n. This deliberately loose bound suffices because no head rule consumes
more than three arguments before spending a source step. `captures` proves
that a successful computation can be replayed on this prefix without
inspecting the unknown stack tail. At an exposed variable it retains the
successful residual computation and its smaller source index, unless the
source was already a variable. That variable case is handled directly by
the environment's demand relation.

## Normal readback

`NormalReadback.lean::normalReadback` recursively replaces residual head
arguments by normal readbacks at the preceding index. It joins all explored
head results and abstracts the fresh prefix variables. It also joins the
preceding readback, retaining the demands at smaller indices.

The two checked properties are

```text
normalReadback_le:
  denote (normalReadback n t) ≤ eval t

normalReadback_demand:
  related source/replacement environments at index n →
  Demand n (instantiate t sourceEnv)
    (denote (normalReadback n t) replacementEnv).
```

The second property is the substantive completeness step. After head
exposure, the smaller index relates every residual argument to its normal
readback, including duplicated demands. The related head variable then
retains the residual successful computation. Short stacks are extended using
arbitrary related arguments and discharged by order extensionality; longer
stacks retain their tail. `Demand.top_of_full_prefix` isolates this argument.

`Bohm/Cover.lean::bohm_head_cover` applies this to a bounded successful trace
of a closed code. The context-continuity theorem from
`ObservationContinuity.lean` then lifts head coverage to arbitrary contexts.
The older fuel-bounded normalizer in `Bohm.lean` remains sound-only; it is not
used to assert completeness.

## Consequence and remaining work

For an observation of an admissible pair `(r,s)`, one can now approximate r
in its context with s fixed, then approximate s with the chosen normal r₀
fixed. Monotonicity preserves admissibility:

```text
r₀ ≤ r, s₀ ≤ s, r ∘ s ≤ I  →  r₀ ∘ s₀ ≤ I.
```

This supplies the proposed reduction to finite normal pairs. The independent
problem of covering their observations by generated pairs remains open.
Likewise, SEMI raise still needs a canonical separation argument. Neither
follows from approximation alone. A whole finite normal pair need not be
compact: do not infer its domination by one finite generated join merely
from finite syntax.
