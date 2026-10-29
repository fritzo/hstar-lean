# Review checkpoint

Historical checkpoint prepared on 2026-10-29 at commit `8027762`.
Work subsequently resumed following [the advisor review](advice.md).
Later progress is recorded in [the proof plan](proof-plan.md).
The main A theorem and the complete SEMI theorem are **not proved**.
There are no placeholder proofs or added calculus axioms.

## Proved results and useful entry points

1. **Concrete observation semantics.** `Observation.lean` defines finite head
   success and solvability using TOP probes. `Contextual.lean`,
   `Computation.lean`, `Behavior.lean`, and `Solvability.lean` prove the context
   lemma, genericity, extensionality, and the nontrivial bounded ordered SKJ
   algebra. `Constants.lean` eliminates the instrumented constants: every
   behavior has a finite closed SKJ representative.
2. **Least fixed points, corrected V, and DIV.** `LeastFixedPoint.lean` proves
   operational leastness, and `FixedPointApproximation.lean` proves finite
   unfolding in every context. `DefinableClosure.lean` implements
   `V a x = μy. x ⊔ a y`. `Div.lean::div_definable` gives a finite SKJ closure
   whose fixed points are exactly BOT and TOP, independently of A.
3. **A sound finite A candidate.** `PairEnumeration.lean` compiles a recursive
   aggregate of Church pairs. `GeneratedPairs.lean::generatedPairs_isLUB`
   proves its exact supremum characterization for the generated family.
   `generatedPairs_le_admissible_bound` proves it lies below every upper
   bound of all admissible pairs. This is the soundness half of the target.
4. **An independent SEMI candidate.** `SemiCandidate.lean` closes conjugation
   over the generated family. It is extensive and idempotent and fixes BOT,
   I, and TOP. `HeadCheckArity.lean` proves all finite arity and outward
   bubbling checks, which this candidate dominates. `SemiJoin.lean` proves
   that the candidate preserves binary joins.
5. **Finite tree and head approximation.** `LambdaSubstitution.lean` verifies
   scoped source substitution and beta computation. `Bohm.lean` normalizes
   with fuel to finite normal approximants, allowing joins at every node,
   and proves soundness. Full approximation completeness remains open.
   `HeadExposure.lean::converges_head_bound` separately proves uniform finite
   head information directly from successful computations.

## Exact candidate and missing main lemma

Pairs are always **retraction first**. The seeds are

```text
(I,I), (BOT,TOP), (DIV,BOT), (W,joinArgs), (C,C),
(lower,K), (push,pull).
```

The generators are

```text
post(r,s)       = (B r, B s)
pre(r,s)        = (CB s, CB r)
compose(p,q)    = (p.r ∘ q.r, q.s ∘ p.s).
```

Higher-type conjugation is derived by `compose(post(q), pre(p))`.
The recursive term includes the previous stage, the seeds, both unary
generators, and all pairwise compositions. Its finite unfoldings equal
explicit finite lists of generated pairs. The operational approximation
proof also establishes this supremum when applied to an arbitrary callback;
no distribution over joins in callback arguments is assumed.

The remaining main lemma is

```text
∀ r s, r ∘ s ≤ I → ⟨r,s⟩ ≤ generatedPairs.
```

`generatedPairs_isLUB_of_complete` shows precisely how that lemma would
complete the supremum theorem. It is a conditional theorem, not a proof of
the missing hypothesis. The candidate may need further sound generators.

## Immediate SEMI obligations

Write S for the finite SEMI candidate. A sufficient next pair of theorems is

```text
x ≠ BOT  →  I ≤ S x                         (repair)
x ≰ I    →  S x = TOP                       (raise).
```

Together with the already proved closure and BOT/I/TOP equations, these
give the full fixed-point classification. For example, a fixed point other
than BOT is above I by repair; if it is also below I it equals I, and otherwise
raise forces TOP. Neither implication above is yet proved in full.

The new head-bound theorem offers a short route to repair. Any observable
code t has some arity n+1 such that, uniformly for all input environments,
its application bounds either TOP or an input i applied to k BOTs. Choose
the first input to be `K^(n+k) x` and the others TOP. Then append k TOPs.
For i=0 the resulting lower bound is

```text
K^n x TOP^k ≤ L^(n+k) t x,
where L f = lower ∘ f ∘ K.
```

The left side is the action of `lower^k ∘ K^n`. Cancelling matching
lower/K pairs leaves I, a positive K power, or a positive lower power.
The latter two cases are already raised to TOP by the arity checks (for
lower, use `push ≤ lower`). A later input or genuine TOP gives TOP directly.
Closing these steps should prove `I ≤ headCheck t ≤ S t`. This argument
has **not** yet been formalized beyond the uniform head-bound theorem.

The raise theorem still requires detecting internal deviations after
higher-type specialization. Full finite Böhm approximation and canonical
separation remain the proposed route. Infinite joins at each tree node
must be handled through finite observations and explicit approximation;
the existing finite syntax alone does not prove this passage.

## Points deserving mathematical review

- Does the concrete head-solvability/contextual definition match the intended
  H* observations? A formal comparison with the older Coq development has
  not been proved. The current model contains finitely representable
  behaviors; no theorem about all elements of a D∞ model is claimed.
- Is the generated family sufficient for A completeness, or is a further
  sound generator needed? The corrected copy/join orientation is `(W,joinArgs)`.
- Can the dissertation's specialization/separation argument be made precise
  for the raise theorem and then for arbitrary admissible pairs? In
  particular, the existing proof does not assume the dissertation's informal
  completeness or coherence claims.

## Verification

Run `lake build` from the repository root. The formal results are checked by
Lean with warnings treated as errors. Key new modules have also been run
through `lake env leanchecker`, and exported theorem dependencies have been
inspected with `#print axioms`. They use only Lean's standard logical axioms
(`propext`, `Quot.sound`, and where needed `Classical.choice`), with no
`sorryAx` or added equational/semantic axioms.
