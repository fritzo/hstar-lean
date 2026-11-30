# Archived development history through A

Archived on 2026-10-29 after `b6733c1`. Statements about open obligations
below describe their status at the time. The [current proof plan](proof-plan.md)
supersedes this running log. The final A milestone on 2026-10-30 is
summarized at the end.

# Plan for proving SKJ-definability of A

Status, 2026-10-29: the concrete observation model and independent DIV and
SEMI definability theorems are proved. A remains open. SEMI's code milestone
is `b6733c1`; see [the proof](semi-separation.md) and
[the review checkpoint](review-checkpoint.md). The progress entries below
retain the historical status at each earlier stage.

## Objective and conventions

Construct a finite closed SKJ term `candidate` and prove

```text
⟦candidate⟧ = ⨆ { ⟨r,s⟩ | r,s closed SKJ terms, r ∘ s ⊑ I }
⟨r,s⟩ = λf. f r s
```

Equality and order must agree with the intended H* observational semantics.
The condition is an inequality, with no extra requirement on `s ∘ r`.
The final witness has no primitive A, infinitary join, or semantic oracle.

Use `../pomagma-private/pomagma/theory/closures.theory` as the reference for
the corrected V and P definitions. In lambda notation these give
`V a = Y (λg. I ⊔ a ∘ g)` and `P a b = V (a ⊔ b)`.
Their required properties still need Lean proofs in the chosen semantics.
In particular, do not distribute left composition over binary joins.

The dissertation's Simple construction applies V to an aggregate of
section–retract instances. Its equivalence to this A is not established.
The old Coq construction uses pairs in section-first order; translate that
convention explicitly. The Z3 construction uses retraction-first order and
is a candidate, not a proof. Audit borrowed statements against the corrected
theory; for example, Z3 also asserts a reversed-composition recursion for V.

## Working arrangement

The assistant owns Lean implementation, proof organization, verification,
Git hygiene, and maintenance of this plan. Fritz supplies mathematical
intuition and reviews semantic choices and proposed arguments. Review
summaries should state mathematical conclusions and remaining assumptions
without requiring knowledge of Lean.

Work directly on `main` in the current checkout, as requested by Fritz.
Make small coherent commits at verified milestones, preserving unrelated
changes. Keep publication and merging separate from local development.
Update this document with completed results, exact unresolved lemmas, and
changes to the proof strategy. Add focused mathematical notes when needed.

## 1. Settle the mathematical route before building extensive machinery

Write a short specification of the observation/convergence predicate,
closing contexts, and observational preorder, checking the dissertation and
Coq definitions carefully. Specify the treatment of join, bottom, top, and
extensionality; ordinary nondeterministic evaluation is not a substitute
for establishing the intended theory.

Express the target first as a least-upper-bound property in the observational
quotient if possible. This can state the exact existence problem without
first constructing a completion of the entire language. If a completion is
used, prove that its embedding preserves and reflects the relevant order
and preserves any supremum already established. Do not assume the quotient
has all suprema or that arbitrary completions preserve application.

Transcribe the Z3 candidate into mathematical notation and check each base
pair and each operation on pairs. Compare it with the older composition and
conjugation construction. Seek a precise completeness lemma and a credible
argument for it before selecting a large library of auxiliary theorems.

Exit criterion: agreed semantic specification, a candidate or clearly stated
candidate alternatives, and an explicit account of the unresolved
completeness argument. A failed candidate should be revised at this stage.

## 2. Build a small verified language interface

Keep the existing finite SKJ syntax as the final output language. Add derived
I, B, C, W, composition, and Church pairs with proved application equations.
Use those equations in proofs instead of repeatedly unfolding SK expansions.

Introduce open combinatory expressions and substitution as needed. Prove a
simple bracket abstraction theorem: applying an abstracted expression is
equal to substituting its argument. This supplies finite witnesses for
lambda-written definitions. Choose binder representation to minimize
substitution proof overhead; do not port the whole Coq syntax framework.

Start with the standard I/K/S abstraction cases. The free-variable B/C cases
are reasonable later additions; each needs a correctness theorem. Separate
eta-based and join-based optimizations from purely computational rules,
since they require additional semantic laws. The implementation in
`../pomagma-private/pomagma/reducer/pidgin.cpp` is a source of such rules,
not part of Lean's trusted computing base.

Exit criterion: readable combinator definitions compile to finite SKJ terms
with a proved substitution/application theorem.

## 3. Establish the semantic foundation actually needed

Define observational comparison from the agreed observation and contexts.
Prove its preorder and congruence properties, and obtain a quotient order.
Prove the required S/K equations, join least-upper-bound property,
monotonicity, function-position distributivity, and extensionality results.
Use explicit hypotheses for abstract algebraic lemmas while this connection
is under construction; every such hypothesis remains a visible obligation.

Define Y, bottom, and top by finite terms where used, and prove the needed
properties. In particular, fixed-point unfolding alone does not establish
leastness or justify induction over finite unfoldings. Prove the relevant
approximation/continuity results rather than assuming them from notation.

Prove DIV's range theorem and make SEMI definability an explicit waypoint:
construct a finite SKJ closure whose fixed points are exactly BOT, I, and TOP.
Seek a proof independent of A, so the waypoint can help construct A without
circularity. Prove the corrected V and P results to the extent needed.

Exit criterion: the algebraic and approximation lemmas used by the candidate
hold in the intended observational semantics, with outstanding bridge
lemmas explicitly recorded if some candidate work proceeds earlier.

## 4. Prove candidate soundness

Define the inductively generated family of pairs corresponding to the
candidate, and show every generated pair satisfies `r ∘ s ⊑ I`.
Prove that finite unfoldings of the candidate represent the intended finite
joins of generated pairs, accounting for nested uses of the candidate.
Do not assume arbitrary callbacks distribute over joins in their arguments.

Use the appropriate approximation theorem to pass to the recursive term.
Prefer the general statement that every upper bound of all admissible pairs
also bounds the candidate. This supplies the leastness half of the target
without presupposing the existence of A as a term or semantic supremum.

Exit criterion: a finite candidate whose interpretation is below the
specified supremum, or the equivalent upper-bound induction theorem.

## 5. Prove candidate completeness

The required statement is

```text
∀ r s, r ∘ s ⊑ I → ⟨r,s⟩ ⊑ candidate.
```

Investigate a finite-observation argument using Böhm approximants and
separation: a successful observation of any admissible pair should also
succeed on some finite unfolding of the candidate. State precisely which
approximation or separation theorem yields this conclusion and prove it.
This is a proposed route, not an established theorem about the candidate.

Join-calculus Böhm trees may have infinite joins at every node. Do not import
deterministic Böhm-tree arguments without proving the corresponding result
for this setting. Explore a game or probe presentation of finite observations,
using DIV as a two-valued observation space. Any passage from enumerable
definable probes to a whole D∞ model requires a stated density/separation
theorem and continuity proof; countability by itself establishes neither.
Keep the definable H* fragment distinct from arbitrary model elements.

It may suffice for a finite join of generated pairs to cover each finite
observation. Do not demand that every admissible pair be literally generated,
or that one generated pair dominate it, unless the proof needs that stronger
claim. Likewise, a proof only for exact section–retract pairs is insufficient
without an additional argument covering `r ∘ s ⊑ I`.

This is the main research uncertainty. The dissertation's type correctness
argument and the unfinished Coq Böhm-out lemmas are useful inputs, but neither
is automatically a proof of this statement. Seek Fritz's intuition here
early and revise the dependency plan around the resulting lemma.

Exit criterion: every admissible pair lies below the finite candidate.

## 6. Assemble and audit the final result

Combine upper-bound and leastness theorems to obtain the target supremum
characterization. Export the finite SKJ witness and, if needed, transport
the result into the specified semantic completion.

Run `lake build` for each implementation milestone. Inspect dependencies of
the final theorem with `#print axioms`; exclude `sorryAx` and additional
unproved mathematical axioms. Ordinary Lean logical foundations are distinct
from unproved calculus assumptions. Record which statements are proved,
conditional, or still conjectural throughout development.

Keep computational experiments separate from proof evidence. Measure term
size or elaboration time only if compilation becomes expensive; then add
verified abstraction optimizations rather than expanding a compiler project
in advance of the mathematics.

## Decisions from review

- Use the Z3 candidate as a starting point, with freedom to replace it.
  Its V/P theory retains the known bug; corrected Pomagma definitions prevail.
- Mathlib and CSLib are authorized when useful. Favor conventional definitions
  and proof interfaces suitable for community review; neither dependency is
  needed for the initial bracket abstraction theorem.
- Investigate de Bruijn lambda-kappa syntax from
  `../pomagma-private/doc/reducer_design.md`. The referenced `../pomagma`
  checkout is absent here. Kappa is the explicit constant-function constructor
  `KON t = K t` and does not extend the variable context.
- Treat independent DIV and SEMI theorems as waypoints toward A.
- Explore finite-observation games and topology as well as tree arguments.
- Commit frequently at verified milestones.

## Progress

- Added reduction composition and application congruence lemmas.
- Implemented scoped open expressions and I/K/S bracket abstraction.
- Proved that applying a compiled abstraction reduces to substitution for
  every body and every closed-term environment.
- Defined B, C, W, composition, and Church pairs as finite SKJ terms and
  proved their application laws using that abstraction theorem.
- Defined Turing's fixed-point combinator as a finite SK term and proved
  its unfolding law and every finite iteration of that law. Leastness is
  a separate semantic obligation.
- Added Mathlib pinned to v4.35.0 and adopted Lean's module declarations.
- Proved the corrected saturation construction for monotone maps on any
  complete lattice: leastness, closure properties, the universal closure on
  monotone maps, the correctly oriented function-space fixed-point formula,
  intersection laws, and finite unfolding approximation under Scott continuity.
  See [closure proof notes](closures.md) for the exact scope and remaining bridge.
- Proved a Scott-continuous powerset counterexample to reversing the
  function-space recursion. This protects the general order-theoretic proof
  from the tempting false identity; it is not a constructed SKJ model.
- Added an algebraic interface with explicit S/K, order, join, and
  extensionality hypotheses; proved interpretation soundness for reduction
  and bracket abstraction at arbitrary semantic arguments.
- Proved admissibility of the identity, exchange, and copy/join pairs and
  preservation under composition and pre/postcomposition.
- Found and proved a separate bug in the Z3 candidate: its `(join, copy)`
  base pair has the wrong orientation. The correct pair is `(copy, joinArgs)`.
  The wrong pair violates `r ∘ s ≤ I` in every nontrivial bounded ordered
  algebra satisfying the stated hypotheses. See [candidate notes](candidate.md).
- Defined concrete finite head observations on SKJ syntax instrumented with
  explicit BOT/TOP. Proved monotonicity under syntactic information increase,
  persistence under additional arguments, and sufficiency of TOP-only probes.
- Proved that the intended DIV observation profile (insert any finite number
  of TOP probes) has exactly two possible trace sets. The subsequent DIV
  milestone supplies its finite SKJ implementation.
- Defined contextual comparison for the concrete observations. Proved
  genericity with simultaneous replacement, hence contextual equivalence
  to BOT exactly for unobservable terms. Proved contextual equivalence to
  TOP for terms successful on every stack. These proofs account for S
  duplicating its arguments.
- Proved S/K contraction and expansion sound for concrete contextual
  observations, by induction on bounded successful computations. Proved
  that inclusion of successful head-trace profiles implies contextual order.
- Constructed the concrete observational quotient as a nontrivial bounded
  join-semilattice, with monotone application, S/K equations, and distribution
  of joins in function position.
- Proved the solvability-trace context lemma and order extensionality.
  The concrete quotient now instantiates `OrderedAlgebra`; the candidate's
  algebraic lemmas therefore apply to this concrete observation semantics.
- Proved finite SKJ definitions of the instrumented constants: Ω represents
  BOT and Θ J represents TOP. Eliminated BOT/TOP from every instrumented code,
  proving that every concrete behavior has a finite SKJ representative.
- Added internal I/B/W head instructions, proved their equivalence to the
  existing finite SK definitions, and extended constant elimination to them.
  These support a literally recurring head program for the next leastness proof.
- Proved operational least-prefixed-point induction for a finite SK
  fixed-point implementation. Each recursive unfolding strictly decreases
  the length of a successful head observation.
- Implemented the corrected closure V in finite SKJ syntax in the concrete
  observation quotient, with unfolding, leastness, and idempotence proofs.
- Completed the independent DIV waypoint: the finite term V K is a closure
  whose fixed points are exactly BOT and TOP. Proved that observable inputs
  go to TOP and unobservable inputs go to BOT. The exported theorem is
  `Hstar.Observation.Behavior.div_definable` in `Hstar/Div.lean`.
- Proved fixed-point approximation in every concrete program context: every
  successful observation already succeeds on a finite bottom-based unfolding.
  This accounts for simultaneous replacement and S/W duplication.
- Proved finite trace separation for failed comparisons, specialized to I.
  The remaining SEMI separation problem is to replace arbitrary witnesses
  by canonically generated probes.
- Added finite, scoped de Bruijn lambda-kappa syntax, its finite SKJ compiler,
  and semantic lambda/kappa application laws. Its normal-approximant grammar
  permits joins at every node. The full observational approximation theorem
  was subsequently proved as recorded below.
- Proved capture-avoiding source renaming/substitution and semantic beta
  correctness, with lambda and kappa handled separately.
- Implemented a fuel-bounded normalizer to finite Böhm trees, permitting
  joins at every node. Proved that its output compiles to a finite normal
  lambda-kappa term and lies below its source in the concrete observations.
  This normalizer remains sound-only; the later normal-readback construction
  supplies observational approximation completeness independently.
- Proved exact section/retraction equations for lower/raise and push/pull.
  Their finite closure checker fixes BOT, I, and TOP. It detects every
  positive finite arity mismatch and bubbles an error outward through any
  finite matching arity. These generalize dissertation lemmas 3.6.11–14
  and 3.6.16–17. The checker is a component of SEMI, not yet a SEMI witness.
- Constructed a finite recursive aggregate of the corrected Z3 bases and
  the dissertation's lower/raise and push/pull bases, closed under
  precomposition, postcomposition, and pair composition. Proved exact
  finite-list unfolding and that its interpretation is the supremum of
  precisely the inductively generated pairs. Higher-type conjugation is
  derived from pre/postcomposition and composition.
- Proved every generated pair admissible. Consequently the finite candidate
  lies below every upper bound of all admissible pairs: the soundness half
  of A's supremum specification. `admissiblePairSet` states the exact target
  family; the unresolved converse is that every member lies below the
  candidate. See `GeneratedPairs.lean`.
- Constructed `Term.semiCandidate` independently of that converse by closing
  conjugation over the generated family. Proved it fixes BOT, I, and TOP,
  is extensive/idempotent, and dominates all the arity/bubbling checks.
  Proving that it has no other fixed points is the remaining SEMI theorem.
- Proved that both components of every generated pair preserve binary joins.
  This passes to aggregate conjugation and to V, so the SEMI candidate
  preserves binary joins. This handles finite joins in the planned
  structural separation proof without assuming determinism of Böhm trees.
- Proved symbolic replay of every successful finite head computation. An
  observable closed term has a finite head skeleton that bounds its action
  uniformly at arbitrary semantic arguments. This is enough head information
  to attempt the repair lemma without waiting for full Böhm approximation.
  This head information was subsequently used to prove repair, as recorded below.
- Following the advisor's review, proved SEMI repair directly from the uniform
  head bound: every input other than BOT is sent above I. In particular, every
  nonbottom input below I is sent exactly to I. This uses only the elementary
  arity checker; it is independent of the rest of the pair generators.

## Priorities after the advisor review

See [advice](advice.md) for the review. Prioritize falsifiable completeness
evidence and an explicit paper argument, alongside generator-independent
observational Böhm approximation. A bounded search must distinguish lack of
a witness within its bounds from a proof of incompleteness. SEMI raise remains
a test of generator completeness, rather than an easier substitute for it.

The target must be stated in a completion. Quotient-level least-upper-bound
theorems alone do not justify transport to an arbitrary completion. Prove the
embedding and the required finite-unfolding supremum preservation explicitly;
do not assume that a plain ideal completion has that preservation property.

`ObservationCompletion.lean` now constructs the union completion of solvability
profiles and proves the embedding's order reflection, binary-join preservation,
join density, and fixed-point unfolding supremum preservation. Candidate
soundness holds against arbitrary upper bounds there. `Completion.ADefinable`
states the completed observation-order target, with an explicit equivalence
between its missing upper-bound inequality and the original completeness
lemma. Extension of application and comparison with a specified Scott model
remain obligations; this construction alone is not yet a completed model
of the whole calculus.

`ObservationContinuity.lean` now proves the required context continuity:
if a directed family covers a term's solvability profile, every successful
context observation already succeeds on a member of the family. A finite
head-computation induction handles duplicated occurrences and merges
demands using directedness. This is a bridge for completion application
and for lifting a head-approximation cover to arbitrary contexts; a cover
by finite Böhm approximants is now proved by the later finite-demand induction.

`Head/Replay.lean` retains the particular residual success under arbitrary
closed argument substitutions, with strictly decreasing fuel except for an
already exposed variable or TOP. `Head/Readback.lean` compiles the result to
a finite closed head form below the source while preserving the original
solvability probe. Its residual arguments need not yet be normal.

`Bohm/Approximation.lean` proves directedness of finite normal approximants
and reduces full contextual approximation to the explicit `BohmHeadCover`
proposition. `Bohm/Cover.lean` now proves that proposition and exports
unconditional context approximation and order density. The finite-demand
relation in `FiniteDemand.lean` handles related replacements of argument
stacks. `BoundedHead.lean` explores a finite set of symbolic head paths, and
`NormalReadback.lean` proves normal readback preserves all demands at the
source index. This resolves simultaneous residual demands without bounding
the replacement's compiled runtime; see
[Böhm approximation notes](bohm-approximation.md).

The concrete observation model supplies the ordered SKJ interpretation used
by the DIV and head-check theorems. The complete-lattice results are separate
abstract results. Remaining proof obligations are canonical separation
using higher-type conjugation and the
completeness characterization of the sound finite A candidate.

Completeness now has proved local cases: six elementary seeds are adjoint
pairs, hence have the greatest admissible partner with either component
fixed. Composition and pre/post operations preserve this property. The
remaining DIV/BOT seed has the same maximality in the definable fragment,
using context continuity and the proper unfoldings of `fixed J = TOP`.
This proves whole-pair coverage for the diagonal/K stress case. It does not
yet supply the required decomposition of arbitrary finite normal pairs;
see [adjoint pair notes](adjoint-pairs.md).

The continuation pair `(λq.q I, λx k.k x)` is proved admissible and outside
literal generation, because its section does not preserve binary joins.
This invalidates a literal-generation completeness route, not the current
supremum conjecture. All tested continuation observations had generated
witnesses. The author is considering additional generators or other
definition strategies; see [the counterexample](generator-counterexample.md).

Following the review at `8252292`, `Pair/Approximation.lean` proves the exact
reduction of completeness to admissible finite normal pairs. The working
[case analysis](pair-decomposition.md) distinguishes the solved bottom case,
the open join-amalgamation case, and nonlinear head interactions.
`Pair/JoinObstruction.lean` proves that Church pairing fails to distribute
even for admissible pairs sharing a section, and that self-application has
two admissible sections with no common admissible upper bound.
`ContinuationPairs.lean` verifies the proposed continuation lift, its coverage
of projection/injection, and the stronger exact SEMI-based sections from the
review. Their greatest-partner property remains conditional on SEMI raise.

The old-note summary in [ideas](ideas.md) suggests grouping constructions by
their section, matching Fritz's proposed rule to join retractions when quoted
sections agree. `ContinuationClosure.lean` now gives a finite exact pair that
joins all the notes' n-ary continuation retractions while retaining their
shared continuation section. This is one concrete common-section closure,
not a proof of general amalgamation or of the original candidate's coverage.
`Pair/Aggregate.lean` also distinguishes the aggregate's proved callback-join
law from the possible nonlinearity of its outputs; the misleading old-note
heading has been corrected.

`Archive/QuotedPairs.lean` implements finite certificates with stored section code.
Its syntactic sharing check permits joining retractions and carries a proof
of admissibility for every successful construction; instrumented output
codes can be erased to finite SKJ. A finite SKJ interpreter for the whole
quoted enumeration and its completeness remain separate obligations. The
continuation arity-zero/arity-one example proves that the joined retraction
can retain a mixed-use observation absent from both individual alternatives.

## Short research cycle after the old-note review

The user requested roughly tenfold shorter checkpoints. The first cycle
tested fixed-section coverage rather than building a quotation interpreter.
`ContinuationCoverage.lean` refutes greatestness of the entire tuple-arity
closure by the exact discard retraction `q ↦ q K BOT`, and checks a genuinely
nonlinear nesting move retaining the continuation section.
`Archive/ContinuationSaturation.lean` gives a finite exact pair covering all old
generated-pair queries, tuple arities, nesting, and shared joins. It strictly
extends the arity closure, but its stated coverage is a generated fragment;
general reconstruction of admissible finite normal interactions remains
the central missing argument. See the detailed equations and limits in
[pair decomposition](pair-decomposition.md).

The bounded SEMI pass produced `Semi/Separation.lean`. A `GeneratedClash f`
is a concrete old generated pair whose conjugation sends f to TOP. Such a
certificate implies SEMI raise. Certificates lift through both postcomposition
`B f` and precomposition `CB f`, using only existing generated pairs.
For precomposition, one further push/pull check bubbles the error out.

This is exercised on a finite normal example rather than only on arity
errors. For `d x = x x` and `f h x = h (x x)`, a generated clash for d lifts
to one for f. Thus `semiCandidate f = TOP`, while `headCheck f ≠ TOP`.
Indeed, both elementary actions send f to I, and `headCheck f ≤ f ⊔ I`,
which is strict. This proves a concrete need for the higher-order moves.

`semi_raise_of_bohm_clashes` states and proves the sufficient bridge from
finite-tree certificates to full raise:

```text
(∀ b : Bohm 0, b ≰ I → GeneratedClash b)
  implies (∀ f, f ≰ I → semiCandidate f = TOP).
```

The premise remains open. The next short cycle should test a structural
clash-extraction argument on finite normal trees, using the checked lifting
rules, rather than build a general annotation engine first. It must address
independent variable identities, arbitrary head arguments, joins, and a
decreasing measure. These certificate rules alone are not a completeness
proof. General finite-pair reconstruction for A also remains open.
The checked rules, the arity-checker counterexample, and the next mixed
dependency test are recorded in [SEMI separation](semi-separation.md).

The next continuation solved that test: for `g h x = h (x (h x))` and
`P = (push,pull)`, checked equations give `P[pre(P)[g]] = DIV` and
`P[DIV] = TOP`. Thus three elementary pair operations give a generated
clash even though the residual argument depends on the same head variable.
The remaining task is general open-term witness extraction, not this
particular shared-variable example.

`TypeClashes.lean` proves the three generic annotation clash rules, using
exact generated atomic assignments even when the atom occurs inside the
compared arrow. `typeClash_iff_fingerprint_ne` characterizes constant-TOP
cross composites by right-spine arity and terminal atom.
`Eta/Errors.lean` proves generated clashes and finite SKJ compilation for
all finite eta-shaped error contexts, with any number of ignored argument
positions on either side. The remaining extraction theorem must connect a
failed finite eta comparison to one of these patterns under a shared exact
type assignment. See [SEMI separation](semi-separation.md) for its scope.

## SEMI proved at b6733c1

`Eta/Extraction.lean::eta_failure_extract` completes the shared-assignment
induction. Finite full binary type trees carry distinct Boolean-path leaf
names. `Eta/Scope.lean` preserves their variable and region invariants;
`ProbeTags.lean` supplies the section application equations. The finite
height budget `(N + 2) * fuel` permits every decomposition needed by the
source-weight induction. One exact generated assignment is chosen before
quantifying over environments, so repeated variables keep the same probes.

Closing the extraction yields `bohm_not_le_identity_clash`. Observational
Böhm density and the existing bridge prove full SEMI raise. Independent
repair then gives

```text
semiCandidate f = BOT   if f = BOT,
semiCandidate f = I     if f ≠ BOT and f ≤ I,
semiCandidate f = TOP   if f ≰ I.
```

`Semi.lean::semi_definable` states the finite SKJ closure theorem with fixed
points exactly BOT, I, and TOP. The witness is the original
`Term.semiCandidate`, using the corrected V and the existing generated
family; no A completeness premise or additional generator is needed.
The finite comparison checker also decides comparison with I for normal
trees at its source-weight bound.

`evalAt_identity_greatest_section` now discharges the earlier conditional
local A theorem: `wideSemiContinuation` is the greatest admissible section
of evaluation at I. General A completeness remains open. In particular,
SEMI's separation proof does not reconstruct arbitrary admissible finite
pairs or solve the join-amalgamation case.

The full build and independent kernel checks pass. The final theorem's
axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`, with no
placeholder proof or added calculus axiom. The semantics remains the
concrete H* observation quotient; transport to a specified Scott/D∞ model
is a separate obligation.

## A proved at f88067c

The adaptive route closed the arbitrary-rank normalization and density gap
at `04c5f86`. A host checker accepted finite normalization certificates and
was proved sound and covering. Subsequent development implemented the full
algorithm in the finite tree-program language, with exact execution proofs
on every raw input, then compiled it to finite SKJ syntax.

The final compiler milestones were:

- `93f5346`: complete single/list normalization execution, with arbitrary
  projection refinements and all 13 rules.
- `62bac44`: exact finite eta and identity comparison, including binders
  and mismatched argument lists.
- `f88067c`: total checked-pair parser, complete admission/descriptor program,
  explicit `Term.aConstructor`, and `Completion.a_definable`.

Verified K/B/C/S abstraction and direct Scott-quoted de Bruijn/kappa
interpretation avoided expansion during compilation and runtime output.
The final construction enumerates certificates and checks the resulting
masked pair; it does not implement adaptive synthesis inside the calculus.
Adaptive synthesis is used only to prove coverage of the accepted family.

`Completion.aConstructor_eq_A` proves equality with the specified full
supremum in the concrete H* observation completion. The full build passes
880 jobs, and a separate Lean kernel replay passes. The theorem depends
only on `propext`, `Classical.choice`, and `Quot.sound`. See the
[A review guide](a-review.md).

Original generated-family completeness, equality with the dissertation's
`Simple`, and comparison with a specified Scott/D∞ model remain separate
questions. None is assumed by the main definability theorem.
