# Proof plan for SKJ-definability of A

Current status, 2026-10-30: **A is open; DIV and SEMI are proved.** The
[archived history](proof-history.md) records the work through SEMI. This
file describes the current proof frontier, following
[the advice at 3e100c1](advice.md#2026-10-29-commit-3e100c1).

## Objective and conventions

Find a finite closed SKJ term t such that

```text
Completion.embed ⟦t⟧ = Completion.A,
A = ⨆ { ⟨r,s⟩ | r ∘ s ≤ I }.
```

Pairs are retraction first. No equality `r ∘ s = I` or condition on `s ∘ r`
is imposed. The witness has no primitive A, infinitary join, or semantic
oracle. Corrected V and P follow the private Pomagma theory. The semantics
is the concrete H* observation quotient and its union completion; a
specified Scott/D∞ comparison remains a separate task.

## Completed foundations

| Result | Main entry point |
| --- | --- |
| Finite SKJ syntax, abstraction, and lambda-kappa compilation | `Abstraction.lean`, `LambdaKappa.lean` |
| Concrete context lemma, extensionality, algebra, and SKJ representatives | `Solvability.lean`, `Constants.lean` |
| Operational fixed points and corrected V | `LeastFixedPoint.lean`, `DefinableClosure.lean` |
| DIV with range and fixed points BOT/TOP | `Div.lean` |
| Finite normal Böhm witnesses for every context observation | `BohmCover.lean` |
| Completed observation order and finite unfolding suprema | `ObservationCompletion.lean` |
| Independent SEMI with range and fixed points BOT/I/TOP (`b6733c1`) | `Semi.lean` |

SEMI uses one exact generated assignment chosen before all environments,
retaining shared variable identities. See [the proof](semi-separation.md),
[the extraction invariant](semi-extraction.md), and
[review reproduction](review-checkpoint.md).

## Finite candidates and exact missing theorem

The original `Term.generatedPairs` closes these seeds under post, pre,
and composition:

```text
(I,I), (BOT,TOP), (DIV,BOT), (W,joinArgs), (C,C), (lower,K), (push,pull).
post(r,s) = (B r, B s)
pre(r,s) = (CB s, CB r)
compose(p,q) = (p.r ∘ q.r, q.s ∘ p.s).
```

The new `Term.extendedPairs` adds two adjunctions:

```text
(K,push),
(E_I,T),       E_I q = q I,       T x f = x ⊔ SEMI f x.
```

These address the unused-binder and evaluation constructors encountered
in reconstruction. No refutation of the original candidate is claimed.
The extension still preserves binary joins in both components.
`PairClosure.lean` proves exact finite SKJ enumeration for any finite seed
list, including against arbitrary completed upper bounds.
`ExtendedPairs.lean` proves the new candidate is below A and contains the
old one. SEMI in the new seed is the already proved original finite term;
there is no circular A assumption.

The current sufficient main obligation is

```text
∀ r s, Admissible r s → pair r s ≤ extendedPairs.
```

`ADefinable_of_extended_complete` gives the explicit finite witness from
this premise. `admissible_pair_bound_iff_bohm` reduces such a bound to finite
normal component pairs. The corresponding successful-observation problem
must retain demands on both components together. For the original family,
`PairProbeReconstruction` is proved equivalent to its exact completeness
obligation. A head probe needs one generated witness; arbitrary contexts
may duplicate the aggregate and use different witnesses for different copies.

## Reconstruction cases proved

- **Simply typed callbacks:** `(push,pull)` witnesses every successful
  finite lambda-kappa callback typable under `S : β → α`, `R : α → β`,
  at any simple result type (`TypedCallbacks.lean`). The proof compares an
  arbitrary admissible source with that one pair by a logical relation.
  The unresolved callbacks need not have this typing.
- **Conjugation callbacks:** for every closed F, the supremum of
  `r ∘ F ∘ s` over all admissible pairs is SEMI F, and each head observation
  has an original generated witness (`ConjugationCompleteness.lean`). The
  conjugation aggregate is already idempotent, so its outer V adds nothing.
- **Retraction heads:** `BohmStrictness.lean` decides strictness of a finite
  normal tree by inspecting its heads. Every surviving head must be the
  first input, branchwise through joins and binders. Arguments are untouched.
- **The interval below I:** every definable map below I is idempotent, and
  composition computes the greatest common lower bound of any two such
  maps (`EtaProjections.lean`). The finite proof factors every successful
  eta comparison through a closed projection built from BOT, I, joins,
  and arrows; Böhm density extends the result to all behaviors. Thus every
  admissible composite `r ∘ s` is idempotent.
- **Source constraints:** each nonzero composite below I has one finite
  lower/K conjugation equal to I (`DeflationCore.lean`). Every observation
  of a zero-composite source has an admissible witness preserving joins in
  both fields (`ZeroCompositeDensity.lean`). The first result does not
  retain the source's observation; the second does not establish generated
  or effective enumeration. Neither is claimed as A completeness.
- **First-order single heads:** arbitrary reordering and duplication of
  bound variables, with BOT/TOP arguments, compile to generated adjunctions.
  The original family covers the case with every binder used
  (`FirstOrderReconstruction.lean`). The extension also covers unused
  binders (`ExtendedFirstOrder.lean`). Every admissible section is covered
  as a whole Church pair.
- **Evaluation:** the extension covers the entire evaluation-at-I class.
  More generally, evaluation at any extended adjoint section has every
  admissible partner covered (`ExtendedPair.evalAt_section_le_extended`).
- **A joined retraction:** the original family covers every admissible
  pair whose retraction is `I ⊔ C` (`ExchangeJoin.lean`). Its section lies
  below `λf x y. f BOT BOT`, and one generated adjunction covers the two
  branches jointly. No distributivity of Church pairing is used.
- **Arbitrary coordinate joins with I:** for every finite map σ from n
  coordinates to n coordinates, the extension covers every admissible
  `(I ⊔ rσ,s)` (`CoordinateJoins.lean`). The map may duplicate or omit
  coordinates. The section is bounded by the BOT mask retaining exactly
  the fixed coordinates of σ, paired with its generated TOP mask. This
  generalizes the exchange join proof without assuming injectivity.
- **Unequal-arity joins with I:** a head which calls its input with j
  arguments beneath n binders, n ≠ j, can only share the BOT section with I
  (`ArityJoin.lean`). Its arguments may depend on the input and binders.
  DIV/BOT covers the whole joined pair; `I ⊔ δ` is an explicit nonlinear
  case. Every nonzero section below I fixes all sufficiently long constant
  spines, so the unequal counts would otherwise force an impossible order
  between two distinct constant arities.
  Conversely every balanced head has an explicit nonbottom common mask
  section (`AritySections.lean`), supplied by one original generated pair.
  This settles existence by arity; general balanced partner coverage remains
  open.
- **Balanced nonlinear iteration joins:** for every finite m ≥ 2, every
  admissible partner of `I ⊔ (λf. fᵐ)` lies below `λf x. f BOT`, which is
  also admissible. `IterationJoin.lean` covers every such whole class by one
  original generated pair; `SquaringJoin.lean` gives the m = 2 case. Nonzero
  argument and result projections would force unequal constant arities
  under iteration. `ProjectionArgumentErasure.lean` passes that constraint
  through finite joins and Böhm approximation to all sections below I.
- **Nonlinear stress:** `(δ,K P)` is admissible exactly when `P P = BOT`.
  The checked finite normal example `(δ,K δ)` has an explicit old generated
  witness for a callback using both components (`NonlinearReconstruction.lean`).
  The negative premise has not been turned into a decision procedure.

## Current frontier and next attempted case

The first-order theorem is for a single head. Joins between head branches,
closed functional arguments outside the covered evaluation classes, and
arguments depending on the distinguished input remain open.

The first concrete join case, `I ⊔ C`, is complete. Its common section bound is

```text
s ≤ λf x y. f BOT BOT.
```

`BohmSpineMeet.lean` merges successful comparisons with two head spines:
matching variables remain and different variables force BOT.
`BohmEta.lean` normalizes application to variables and supplies finite eta
expansion. The finite-tree bound passes to all behaviors by Böhm density.

The arbitrary-arity coordinate case is now complete. `BohmNaryEta.lean`
opens all binders; `BohmRenamedSpineMeet.lean` merges the two successful
comparisons even when the renaming identifies coordinates. Projection
factorization supplies BOT for a mismatching child. `ArgumentMasks.lean`
supplies the resulting literal extended adjunction.

This settles joins with I for variable-only maps of equal input/output
arity, not arbitrary joins of first-order maps. The next focus is the
remaining nonlinear reconstruction obligation, rather than adding more
structural generators without a failed case.

The [callback reconstruction argument](callback-reconstruction.md) gives an
equivalent successful-observation frontier with one shared pair. Exact
witnesses handle root binders, joins, section heads, and every finite
callback accepted at DIV/BOT. Uniform arity clashes and joint pullback of
section trees address further nonlinear cases. `ADefinable_of_residual_heads`
reduces the remaining sufficient obligation to retraction heads whose first
argument becomes BOT at DIV/BOT. It remains conditional. Cancellation can
increase normal-tree weight, but `ClockedProjection.lean` now proves that
replacing `r (s x)` by x strictly shortens every successful head computation,
with all pending arguments retained. `ClockedStrictness.lean` supplies a
smaller computation exposing the input of a strict call. These provide a
computational measure for reconstruction. `PairHeadInduction.lean` carries
out this induction for arbitrary symbolic machine states, including ordinary
SKJ computation and cancellation. `ClockedSectionJoin.lean` and
`PairHeadJoin.lean` also discharge `R (S x ⊔ S y)` with pending arguments:
one branch has a smaller successful source computation, and its exact
generated witness restores the whole join. The general residual retraction
step remains open.

Cancellation now uses `ContextCancellation.lean`: any finite context
uniformly contracted by admissibility and restored by exactness has the
same strict decrease. The main induction therefore also covers nested
`Rⁿ (Sⁿ x)` and identity-wrapped section calls without separate recursion
rules. The open `ResidualRetractionStep` excludes these uniform contexts.

`WrappedArityClashes.lean` handles section calls beneath k binders with
j further arguments whenever k ≠ j, with arbitrary correlated payloads.
For balanced calls, `BalancedCallback.lean` rules out simply post-lifting
the recursive witness: `r (λx. s x x) K I BOT` succeeds at the exact source
`(δ,K)` and fails at every exact post lift. The old lower/K seed passes it.
The next invariant must permit those other witness shapes through binders.

For higher-order and nonlinear cases, use the failed reconstruction case
to drive any new move. The computability stress family remains relevant:
undecidability of admissibility alone does not refute definability, because
an observation can permit lowering unneeded behavior to BOT. A disproof
must exclude every finite definition of A, not merely one generator family.

## Constraints already checked

Church pairing does not distribute over a joined retraction, even when
sections agree. Self-application can have admissible sections with no common
admissible upper bound. Neither separate coverage nor greatest partners
solve arbitrary joins; see [pair decomposition](pair-decomposition.md).

`ArityAdjoints.lean` gives a further boundary: `E = K ∘ push` is fixed below
itself by all post-lifted admissible conjugations, whereas unrestricted
SEMI sends it to I. A lifted-witness reconstruction must preserve its shape;
unrestricted conjugation completeness alone does not finish A.

## Working discipline and deferrals

Use short cycles ending in a checked construction, obstruction, or failed
case. Commit progress on main and reassess after a commit's worth of work
without a new mathematical constraint. Bounded search failure proves no
nonconvergence or incompleteness theorem.

Run the full build and independent kernel checks for proof changes, and
inspect exported theorem axioms. No placeholder or added calculus axiom
counts as a solution. The [module guide](modules.md) indexes proof files.
Application on arbitrary completed elements, the Scott/D∞ comparison,
seed minimization, and a quoted-enumeration interpreter remain deferred.
