# Open-term extraction argument for SEMI

This argument is checked in `Eta/Extraction.lean::eta_failure_extract`.
Together with the endpoints in `TypeClashes.lean` and `Eta/Errors.lean`, it
completes SEMI definability at commit `b6733c1`. `Eta/Compare.lean` proves
soundness of successful finite eta comparisons; `Semi.lean` exports the
final closure and fixed-point theorem.

## Comparison and target

Compare a normal tree b with a variable h applied to a list of pending
variables xs. Lambda adds a fresh variable to the end of xs. At a matching
head with the same argument count, compare the corresponding arguments
against the variables in xs. BOT succeeds; TOP fails; joins need both
branches to succeed. Kappa uses a renamed body with an unused fresh binder.

If comparison succeeds, b is below the target, as checked by
`etaCompare_sound`. For a failed comparison, the proved extraction is

```text
∃ exact generated assignment ρ and EtaError E, ∀ env,
  applyList (etaError E (env h)) (xs.map env)
    ≤ r_out (b [v := s_(Γ v) (env v)]).
```

Here out is the type of h after consuming the pending arguments. The
existential assignment and E precede the universal environment: the same
probes must work for all actual argument values.

## Types and context invariant

Use finite full binary arrow types. A node tag consists of remaining
height and a Boolean path; leaves are named by their full paths. Its
right-spine fingerprint is

```text
(height, path ++ replicate height true).
```

This determines the node uniquely. Two different fingerprints have the
checked exact generated clash assignment.

The variable context Γ maps bound variables to node tags. Maintain:

- Distinct variables have distinct terminal leaf names.
- The type of each pending variable is the corresponding domain along
  h's right spine.
- Any context variable whose terminal leaf lies inside h's node region
  is h itself or one of the pending variables.
- h is absent from xs, and xs has no repetitions.

The last region condition gives a fresh context when descending into one
pending argument. Its domain region contains only its own terminal leaf
among the context variables. Newly introduced domains are the disjoint
left branches along a right spine.

To avoid a dynamic refinement algorithm, start with a sufficiently tall
full tree. Let N bound `xs.length + b.weight`. At comparison fuel f,
require every context height to be at least `(N + 2) * f`. Lambda removes
at most N+1 levels to introduce its fresh domain, leaving the next fuel's
bound. At a head, at most N applications are consumed. This makes every
needed arrow decomposition available.

## Induction cases

- TOP: a uniform exact assignment whose retractions preserve TOP exposes
  `EtaError.top`. BOT cannot have a failed comparison.
- Join: retain the failed branch by monotonicity.
- Lambda: refine the output tag into domain and codomain, add the domain
  tag to Γ and its variable to xs, and apply the induction hypothesis.
  The same E works, by extensionality and the append law for `applyList`.
- Kappa: the lambda case on the renamed unused-binder body.
- Wrong head: distinct context terminal atoms give a fingerprint clash.
- Wrong arity: two different suffix lengths of the same tag have different
  heights, hence different fingerprints.
- Matching head: exactness cancels the output wrappers. Keep the failing
  argument, replace all others by BOT, and use
  `etaError_child_apply` to wrap its E at the correct position.

Head expansion needs a lemma expressing application of a type section to
a finite argument list: each argument is transformed by the matching
domain retraction, and the terminal result by the remaining section.

## Closing the proof

For a closed lambda, start with a one-variable context and xs empty.
The displayed lower bound becomes `etaError E ≤ pairConjugate p b`.
`etaError_generatedClash`, monotonicity, and
`GeneratedClash.of_conjugate` then give a clash for b itself. Closed
kappas use renaming from the empty context; closed joins retain a failed
branch. Choose fuel at least the structural weight of b.

Soundness of successful comparison forces every b not below I to fail.
The resulting finite-tree clash theorem supplies the premise of
`semi_raise_of_bohm_clashes`. Together with repair, this proves the
range and fixed-point classification of SEMI.

The scope and type-region invariants are checked in `Eta/Scope.lean`; the
type-height budget and extraction induction are checked in
`Eta/Extraction.lean`. No invariant or extraction step is assumed as an axiom.
