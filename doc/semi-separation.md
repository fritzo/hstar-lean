# SEMI definability — proved

The original finite candidate is proved to be a closure with fixed points
exactly BOT, I, and TOP in the project's concrete H* observation semantics.
The proof is independent of A completeness. The witness is the existing
`Term.semiCandidate`; no new seeds were added to its generated family.

The main exported theorem is
`Hstar.Observation.Behavior.semi_definable` in `Hstar/Semi.lean`.
The code milestone is commit `b6733c1`.

## Result

For every behavior f, the candidate satisfies:

| Input | Output |
| --- | --- |
| f = BOT | BOT |
| f ≠ BOT and f ≤ I | I |
| f ≰ I | TOP |

It is extensive and idempotent. In particular,

```text
semiCandidate f = f  iff  f = BOT or f = I or f = TOP.
```

`semiCandidate_raise` proves the previously missing third case.
`semiCandidate_fixed_iff` and `semi_definable` complete the waypoint.
`identityCompare_iff` also proves that the finite eta checker decides
comparison with I for finite normal Böhm trees once its source-weight
fuel bound is met.

## Proof

Observational Böhm density reduces a failed comparison with I to a failed
comparison of a finite normal tree. Joins are permitted at every node.
This reduction does not assume that finite syntax is compact.

`Eta/Compare.lean` compares a tree with a variable applied to a pending
argument list. Lambda adds a fresh variable to that list; kappa does the
same with an unused binder. Matching heads compare their arguments with
the corresponding pending variables. BOT succeeds; TOP fails; a join
succeeds only when both branches succeed. Success is proved to give the
claimed observational inequality, under every environment.

For failure, `eta_failure_extract` constructs one exact generated type
assignment and one finite eta-error pattern. The transformed tree dominates
that pattern under every environment. The existential assignment precedes
the universal environment; shared variables are not given independently
chosen probes at their different occurrences.

The assignment uses finite full binary arrow types with distinct
Boolean-path leaf names. A node's right-spine arity and terminal atom
identify it uniquely. `TypeClashes.lean` supplies exact generated
assignments making a cross composite TOP when those fingerprints disagree.
These include atom/arrow clashes where the same atom occurs inside the
arrow, so no unbounded recursive refinement is needed.

`Eta/Scope.lean` proves the scope invariant used by extraction: pending
variables have the required domain types, different bound variables have
different terminal leaves, and only the head and its pending variables
occupy its type region. The invariant survives a new binder and descent
into a selected argument. A conservative finite type-height bound,
`(N + 2) * fuel`, ensures every required arrow decomposition exists.

At a matching head, exactness cancels the output wrappers. The proof keeps
the failing child and bounds the other arguments below by BOT. At a wrong
head or arity, a type-node clash produces TOP. Joins retain a failed branch
by monotonicity; no distributivity in an argument is assumed.

`Eta/Errors.lean` bubbles the resulting finite pattern. Its constructors are
TOP and

```text
child(i,j,E) f x₁...xᵢ x y₁...yⱼ
  = f BOT...BOT (E x) BOT...BOT.
```

Every pattern has a finite SKJ definition and a generated clash. The two
insertion operations are

```text
before(g) = K ∘ g ∘ push,
after(g)  = (B K) ∘ g ∘ (B push).
```

Conjugation by lower/raise undoes `before`; its post lift undoes `after`.
Together with the checked precomposition lifting rule, this handles every
finite argument position without a separate permutation or coherence
assumption.

The closed-tree theorem `bohm_not_le_identity_clash` supplies the premise of
`semi_raise_of_bohm_clashes`. The independently proved repair theorem then
completes SEMI's range and fixed-point classification.

## Review entry points

| File | Role |
| --- | --- |
| `Hstar/Semi.lean` | Final theorem, finite witness, and fixed-point classification |
| `Hstar/Eta/Extraction.lean` | Main shared-assignment induction and closing to finite trees |
| `Hstar/Eta/Scope.lean` | Variable identity and scope invariants |
| `Hstar/ProbeTags.lean` | Distinct finite type nodes and section application equations |
| `Hstar/Eta/Compare.lean` | Finite comparison and successful-comparison soundness |
| `Hstar/TypeClashes.lean` | Exact generated assignments for mismatching type nodes |
| `Hstar/Eta/Errors.lean` | Finite error patterns, bubbling, and SKJ compilation |
| `Hstar/Semi/Repair.lean` | Independent repair half |
| `Hstar/Bohm/Cover.lean` | Observational finite-tree density |

See [the extraction invariant](semi-extraction.md) for more detail.

## Checks and scope

`lake build` passes. Independent `leanchecker` runs pass for the new proof
modules. The main results' axiom dependencies are exactly `propext`,
`Classical.choice`, and `Quot.sound`; there are no placeholder proofs or
added calculus axioms.

The semantics here is `Observation.Behavior`, the established concrete H*
quotient. This result does not extend application to arbitrary elements of
the observation completion or identify that completion with a specified
Scott/D∞ model. A definability was subsequently proved at `f88067c`;
see the separate [A review guide](a-review.md).

As an immediate consequence, `evalAt_identity_greatest_section` now proves
unconditionally that `wideSemiContinuation` is the greatest admissible
section of evaluation at I. The earlier theorem required SEMI raise as an
explicit hypothesis.
