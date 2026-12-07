# Completed milestones: A characterization and concrete types

## Completed pairs and finite cast composition

`Completion.app_osem` agrees with directed oracle evaluation, and
`Completion.aConstructor_eq_sSup_completedPairs` identifies the finite A
term with the supremum over completed admissible pairs. The next completed
algebra law to check is S, whose two occurrences of its argument must use a
shared approximant. See [completed observations](completed-observations.md).

For concrete closures, `IsClosure.comp_isClosure_iff_finite` reduces closure
of their composite to fixedness of its outputs on finite Böhm trees under
the inner cast. With exact readback, `CodeReadback.comp_isClosure_iff_typed`
reduces this to fixedness under the inner cast after applying the outer cast
to each closed typed term. Review with `lake test` and
`lake env leanchecker --fresh Hstar.FiniteCastComposition`.

## Pair quantification under arrows

`SystemF.Ty.isClosure_action` proves closure for both pair-binder actions
when following a quantified body's arrow codomains reaches its own bound
variable or another quantifier. `Ty.action_comp_le` gives the composition
bound with arbitrary free actions. `Ty.denote_closedPairCast` checks the
finite compiler. The rank-two example has a quantifier in an arrow domain
whose body refers to the outer type variable.

`PairExamples.eliminateErased_not_fixed` refutes uncast erasure at that
type. `PairExamples.identity_domain_not_closure` refutes replacing V by
identity in the closure-passing quantifier. The
[pair quantification proof](system-f.md#pair-quantification-under-arrows)
records the hypotheses and the remaining typing and readback questions.

## System F through closure passing

`SystemF.Ty.isClosure_denote` proves closure for every System F type,
including quantifiers under arrows. `SystemF.Tm.closedTerm` compiles
explicit type passing and input casts to finite SKJ terms, and
`SystemF.HasType.sound` proves fixedness in closure-valued type
environments and term environments satisfying the source context.
`SystemF.Tm.denote_subst` proves simultaneous substitution for both
scopes. Both beta and eta equations hold under the corresponding typing
hypotheses, and `SystemF.Examples.identitySelfApplication_denote` checks
the polymorphic identity applied to itself.
See [cast insertion for System F](system-f.md) for the equations and
review commands.

## Application for finitely many bound type variables

`Hereditary.codeRaw_fixed_app_all` proves that fixed points at `a → b`
send fixed points at `a` to fixed points at `b` for every `Code n`, where
`n` is the number of independently bound type variables. The payload
type `any` can occur at either polarity. The proof assigns one distinct
generic pair to each variable. The contextual bound on the application
passes to every admissible assignment by
`GenericABind.Less.semanticLess_of_nameBound_zero`.
See [hereditary casts](hereditary-casts.md#codes-with-payload-atoms).

Review with `lake test` and
`lake env leanchecker --fresh Hstar.Hereditary.CodeGenericApplication`.

## Closure of arbitrary A casts

`TypeConstruction.isClosure_aBind_iff_width_observations` characterizes
closure without restrictions on the generator. The width instances must
cover every observation of identity and every observation of the square
of each finite prefix join. `aBind_comp_le_iff` reduces composition to
two independently chosen pairs when the outer cast preserves binary
joins. `AGeneratorComposition.generator_not_closure` separates that case
from general composition using the disambiguating product cast. Its
instances compose exactly and its identity instance is extensive.
The [generator review](a-generator-closure.md) gives the semantic
criteria, the corresponding source rules, and reproduction commands.
`PartrecCompiler.totality_manyOne_generatorClosure` and
`generatorClosure_manyOne_totality` identify unrestricted recognition
with program totality under computable reductions.

## Generic Surveyor rules

`Hereditary.IsLiteralCode.app_fixed` proves application for one bound
variable, arrows, and arbitrary closure literals. Strictness is needed
for the strict cast laws where specified by `CastGen`, and application
uses only closure of the literals. `IsLiteralCode.closure_fixed_iff`
preserves the fixed-point judgment under the least-closure operator.

`Pomagma.Polynomial.IsSignature` ties the generator and eraser fields of
one finite source term to a common polynomial signature.
`IsSignature.erase_cast`, `IsSignature.reject`, and `signatureCast_head`
give the source-facing erasure, rejection, and head-repair statements.
`Polynomial.raw_comp_eq_div_iff` gives an exact finite comparison of
constructor slots for total signatures of any handler counts.
`Pomagma.Polynomial.IsDivComposition.eq_div` expresses its consequence
with a unary certificate on an existing composition term.
See [the rule audit](pomagma-rules.md#source-terms-for-polynomial-signatures).

## Typed readback and prenex closure

`Hereditary.raw_finite_eq_repair` completes T3.4 for every one-atom
simple arrow code. `repair_longForm` checks the typed eta-long grammar
and `raw_fixed_iff_typedCover` classifies the fixed points by finite
observations. T3.4 is also complete for any finite number of independently
bound atoms. `prenexRaw_isClosure` proves closure with one tagged
attaining assignment per finite source. `prenexRaw_finite_eq_repair`
gives exact finite typed readback, and `prenexRaw_fixed_iff_typedCover`
classifies the fixed points. See [hereditary casts](hereditary-casts.md#prenex-binding).
`prenexRaw_preservesJoin` proves that these casts preserve binary joins.

`Hereditary.codeRaw` adds a payload atom `any` with the identity pair.
Finite code-typed terms are fixed for every code (`codeRaw_fixes_typed`).
Prenex, one-atom and polynomial casts are instances. A finite typed
readback gives closure and join preservation (`codeRaw_of_readback`).
No single assignment attains a payload code (`boox_not_attained`), but
T3.5 is proved: for every code with positive payloads,
`codeRaw_finite_eq_repair` gives exact finite readback, and closure, join
preservation and typed coverage follow (`codeRaw_isClosure`). Closure and
join preservation hold for every code, with `any` at either polarity
(`codeRaw_isClosure_all`, `codeRaw_preservesJoin_all`): A is attained on
exact pairs whose retractions preserve joins, so each instance commutes
with the supremum. See
[hereditary casts](hereditary-casts.md#codes-with-payload-atoms).

The planned-pair supremum and the certified SKJ fixed-point construction
are complete. See [the recursive A audit](generic-abind-audit.md#the-recursive-a-term).
`contextual_open_unit` proves N4; see
[the generic-pair audit](generic-abind-audit.md#the-open-unit-n4).


## Paper proof checkpoint

The pure range property is checked with either pure or SKJ inputs. The
polynomial range results give observation density, the exact nullary count,
and a uniform finite disambiguator. Exposition computations, binder laws,
dependent function types, and the A size audit are indexed in
[the paper proof audit](paper-progress.md). Only review boxes in the paper
source were edited.

The remaining paper claims P3 and P4 are now proved.
`Hereditary.closure_raw` proves raw closure for every one-atom simple arrow
code. `ChurchNumeral.raw_fixed_iff_top_or_finite_joins` classifies all Church
fixed points by observation coverage with finite partial Church trees,
including joins inside successors. Ranked exact probes check forwarding
through recursive payload binders. Finite attainment and composition give
general idempotence, and finite Church repair gives data correctness.

## Search soundness checkpoint

Scoped path tests now prove finite occurrence pruning under binders, with
locally open payloads. The binding checker and context-aware variable
additivity test recurse together, and checked actual bindings justify typed
occurrence paths. The actual peer check takes nine cases and then `rest`;
its checked digit contract restricts all nine case arguments to additive
values. Observer contracts now let the path checker compose through
arbitrarily nested continuation choices and peer checks, including a
target join applied to a continuation. Universal additivity of two Church
pairs is equivalent
to their join collapsing to the pair of joined fields. Pomagma annotation
correspondence, source head-reduction adequacy, and a structural
characterization beyond common pair shapes remain open. See
[the search soundness audit](search-soundness.md) for exact theorem names,
scope, and review commands.

## Generic ABIND checkpoint

`GenericABind.closed_adequacy` and `extended_adequacy` check the generic
head machine against the concrete A constructor. `retractionInfimum`
and `semiTest_contextual_cases` characterize the live retraction and its
forwarding obligations. The full applicative context lemma fails in a
live pair and holds for atom-free terms. The unrestricted mismatch
rewrite and the single-pair head grammar have checked counterexamples.
The operational characterization, exact-pair supremum, and pointwise
adjunction are checked. The closed-instance principle fails by capture
of a forwarding field. `contextual_open_unit` proves the open unit (N4),
and `contextual_retraction_adjunction_open` gives the Galois insertion
for open terms. See the [generic-pair audit](generic-abind-audit.md).

The finite nominal trace characterization settles N5. With N4 it gives
`admissible_unit_observation` for admissible pairs of D. A recursive operand with
only matching heads refutes the finite response cover in N7. The
fresh-section matching and total-arity rejection contracts settle N8
for a bare section returned by the reusable reducer and a finite
nominal rejection witness, respectively. See
[reducer contracts](a-reduction-conjectures.md).

## Operational task checkpoint

Ten of the fifteen new operational tasks are settled: the seven named
DIV shortcuts, the erasure obligation, a sufficient join-context grammar,
independent binder commutation, beta-stable syntactic fusion, restricted
indexed word confluence, typed-payload closure and commutation, and Scott unfolding are proved;
unrestricted coherent rejection and the displayed recursion-placement law
are refuted. See [the task audit](operational-task-audit.md) for exact
theorem names, counterexamples, semantic scope, and remaining work.

Verification passed: full build (949 jobs), `lake test`, ordinary kernel
replay of `PomagmaRules`, `ABinderAudit`, `AIndexedRewriting`,
`JoinContexts`, and `ScottNumeralClosure`. The latter includes
`PolynomialPayloads`. Pinned headline axiom audits use only Lean's
standard axioms. Fresh replay of those five modules also passed.

A second cycle extracted the total finite syntax `Polynomial.repairTerm`
from the rounding proof. `Cast.repairTerm_spec` proves its exact
candidate-plus-erasure contract on every closed finite Böhm tree, including
invalid inputs. At that checkpoint T1.3 still required the broader
head-normal-form scope with arbitrary program payloads. `AFusionSyntax` supplies a total
recognizer with exact acceptance/rejection, copying-beta stability, and a
finite compiled function satisfying fusion. The new exact mixed-composition
criterion asks the outer closure to preserve the inner closure's fixed
points.

Second-checkpoint verification passed: full build (950 jobs), `lake test`,
ordinary replay of `AFusionSyntax`, `PolynomialErasure`, `CastComposition`,
and the final `PomagmaRules`, plus fresh replay of `AFusionSyntax`,
`PomagmaRules`, and `ScottNumeralClosure`. The latter two include the
updated rounding, repair, and composition dependencies. Pinned headline
statements audit all new results, with only `propext`, `Classical.choice`,
and `Quot.sound` (or subsets). Both ordinary and fresh replay use Lean's
kernel, not an implementation-independent verifier.

## Scoped ABIND reducer milestone

The [checked reducer contracts](a-reduction-conjectures.md) record
scoped step readback, the executable retraction matcher, bounded
exposure and forwarding search, and contextual equality of a live
section of TOP. The matcher proof first establishes the upper bound for
all admissible assignments, then uses enlarged exact assignments for the
payload and forwarding lower bounds. Nominal inspection reports finite
witnesses, and reusable reductions carry contextual equality of the full
readback.

`Cast.repairHead_spec` completes T1.3 for closed variable-headed normal
forms with arbitrary program payloads. `AClosureCriteria` checks raw
closure from admissible-instance absorption or directed closure instances.
The [operational task audit](operational-task-audit.md) records the
statements and hypotheses. Later milestones above cover prenex typed
readback and System F typing through closure passing. Mixed composition
and universal-retraction nonexistence remain in [todo.md](todo.md).

## Pomagma rule audit

The [automated coverage plan](pomagma-rules.md#increasing-automated-coverage)
describes how to connect these proofs to the generated Pomagma obligations
and where to address the remaining gaps.

All nine remaining reducer cross shortcuts from R1 are proved in
`PomagmaRules`: BOOX after BOOOL/SUUM/MAAYBE, the three reverse
compositions, and PROOD after BOOOL/SUUM/MAAYBE. The new
`Polynomial.valid_two_handlers_at_one_handler` supplies the missing arity
obstruction; constructor density lifts rejection to arbitrary inputs.
Together with the earlier seven, all sixteen specific unequal-handler-count
shortcuts are checked. See [the shortcut audit](pomagma-rules.md#f-separately-proved-unequal-handler-count-shortcuts).

R1 verification passed: full build (958 jobs), `lake test`, ordinary and
fresh kernel replay of `Hstar.Pomagma.Rules` including `PolynomialComposition`,
and pinned headline audits using only standard Lean axioms.

The two SKJA gaps of 2026-11-09 are settled: `PomagmaRules.suum_i`
proves `SUUM I = INL TOP`, and `PomagmaRules.nuum_inr` proves
`NUUM (INR x) = INR (NUUM x)` for arbitrary x. The generic
`Polynomial.Cast.head_round_eq` gives exact constructor repair for finite
Böhm payloads depending on handlers. Explicit witnesses refute all four
associated comparisons: SUUM against SEMI/UNIT, and NUUM against
MAAYBE/MAYBE. See [the gap audit](pomagma-rules.md#g-skja-gaps-of-2026-11-09).

SKJA verification passed: full build (958 jobs), `lake test`, ordinary and
fresh kernel replay of `Hstar.Pomagma.Rules` (including its rounding and NUUM
dependencies), and pinned headline axiom audits using only `propext`,
`Classical.choice`, and `Quot.sound`.

The 2026-11-23 SKJA clauses are checked. Unary polynomial repair covers
arbitrary closed payload programs and forwarded answer arguments. The
BOOX and SUUM equations include the W, WB, CI, and Y instances.
Leastness proves the composition laws. The NUM invariant holds along
the INR unfoldings and at their least upper bound, yielding
`Y SUCC = Y INR` and `NUM (Y INR) = Y INR`.
[The 2026-11-23 rule audit](pomagma-rules.md#h-skja-constructor-and-fixed-point-rules-of-2026-11-23)

All 49 reflection and cast rules from `todo.md` now have named checked
counterparts in `Hstar.Pomagma.Rules`. Exact partial-signature bridges prove
all ten proposed composition equations. MAAYBE's internal slot order is
`[1,0]`: it shares the nullary slot 1 with BOOOL and unary slot 0 with SUUM.
No proposed rule was refuted and no obligation from that task remains.
See [the full rule mapping and review commands](pomagma-rules.md).
Verification: `lake test`, ordinary and fresh kernel replay of
`Hstar.Pomagma.Rules`, and pinned headline axiom audits.

## Operational A reduction audit

The polynomial erasure tasks from `todo.md` are complete:
`Polynomial.Cast.erase_raw` proves `E (T f) = SEMI (E f)` for every finite
signature, with named equations for MAAYBE, SUUM, PROOD, BOOX, and BOOOL.
`Cast.erase_trichotomy` proves each output is TOP, BOT, or erases to I.
Bottom reflection holds even before casting (`erase_reflect_bot`), correcting
the task's contrary caveat. See [the reduction audit, C3.4](a-reduction-audit.md#3-rejection).

Verification passed: `lake test`, ordinary kernel replay of
`Hstar.Polynomial.Erasure`, `Hstar.AlgebraicTypes`, `Hstar.Boox`, and
`Hstar.Boool`, and fresh replay of the latter three including the generic
erasure dependency. The pinned axiom audit uses only standard Lean axioms.

The [reduction conjecture audit](a-reduction-audit.md) now has checked
binder laws, a strict sharing witness, semantic acceptance/rejection
contracts, closure composition, dependent-function closure, and a finite
nonnumeral inhabitant of the closure-based Church type. Finite partial
polynomial signatures compose by their exact meet when handler counts
agree, and an all-absent signature denotes DIV.

Join-preserving functions commute with A without a strictness assumption
(`aBind_preservesJoin_comm`). This applies to every finite polynomial cast
and proves `rawProod_aConstructor`, the equation `PROOD A = A`. The resolved
task from `todo.md` is recorded under C1.4 in the
[reduction conjecture audit](a-reduction-audit.md#1-binder-laws).

Three proposed rules fail: confluence of the full upper-bound rewrite
system, divergence-biorthogonal characterization of closure ranges, and
unconditional DIV absorption for unequal polynomial handler counts. The
last counterexample uses the two-slot one-payload cast after the one-slot
zero-payload cast, tested on identity.

The [closure-passing translation](system-f.md) proves System F typing
soundness with casts. Ordinary uncast erasure fails already for identity
at a nonidentity domain closure. Nonexistence of a universal retraction
in the concrete quotient remains open.

## Hereditary binding milestone

`Hereditary.closure_raw` proves `V (Hereditary.raw τ) = Hereditary.raw τ`
for every `τ : ProbeType Unit` on arbitrary concrete behaviors. The exact
finite generator and its completed supremum denotation are preserved.
`raw_finite_eq_probe` constructs one exact pair attaining the raw output
on each closed finite Böhm source. Composition gives finite idempotence,
and approximation through the whole context lifts it to all inputs.

`ChurchNumeral.raw_finiteTree` constructs an exact finite partial Church
tree for every finite source. This proves `treeOutputCover`,
`typedOutputCover`, and the P4 theorem
`raw_fixed_iff_top_or_finite_joins`. The uniform readback theorem now
proves `Hereditary.TypedOutputCover τ` for every one-atom code.
See [hereditary-casts.md](hereditary-casts.md).

Verification includes the full build, `lake test`, ordinary replay of all
eight new modules and fresh replay of `Hstar`. The audited declarations
use only `propext`, `Classical.choice`, and `Quot.sound`, or subsets of
these.

## One-field tuple milestone

BOOX is the exact one-constructor, one-payload instance of `Polynomial.raw`.
`closure_rawBoox` and `rawBoox_preservesJoin` specialize the generic proof;
`booxTransport_apply` and `boox_valid_iff` match the source generator and
constant-handler erasure test. BOX is the finite intersection of BOOX with
`λe. CI (e I)`, where `CI x = λf. f x` and I is identity.
`boxCast_fixed_iff` classifies its inhabitants exactly as TOP or a single
box; `boxCast_range`, `boxCast_box_join`, and `boxCast_comp_le_iff` prove
reconstruction, disambiguation, and comparison. No premise remains for
these source rules. Hereditary binding is covered by the milestone above.

The [tuple guide](tuple-types.md) relates SEMI, BOOX/BOX, and PROOD/PROD to
zero-, one-, and two-field tuples, including UNIT as the disambiguated
zero-field counterpart. `Hstar.Observation.Behavior.box_join_ne` separates
a choice of boxes from a box containing a choice. `boxCast_not_preservesJoin` records
the resulting boundary for disambiguation.

Verification passed: full build (928 jobs), ordinary kernel replay of
`Hstar.Boox`, `Hstar.Box`, and `Hstar.TypeExamples`, fresh replay of
`Hstar.TypeExamples` including all imported declarations, and axiom audits
using only standard Lean axioms. The supplied sibling `BooxReview.lean`
also checked unchanged against the rebuilt local imports.

## Generic closure milestone

`PolynomialErasure` proves invalid-input rejection uniformly for every
finite Church polynomial signature. `PolynomialTypes` supplies an explicit
finite A generator for every such signature and proves closure and binary
join preservation. Exact bridges recover all six old raw A closures.
`TypeClosure` adds hereditary arrows and least prefixed points within
closures; `ClosureTypeCodes` compiles the resulting finite grammar with
certified atoms. Its recursive types satisfy ordinary unfolding.

The recursive interpretation is `μ_V F = Y (V ∘ F)`, where V is closure
and Y is the operational least fixed point. This avoids the raw recursive
counterexample `Y I = BOT`; the grammar's `μx.x` instead denotes I.
See [generic-type-closures.md](generic-type-closures.md) for exact statements.

Next mathematical obligation for broader binding: formulate a
variance-sensitive interpretation of arbitrary arrow codes under a fresh A
binder and prove closure for that interpretation. The current polynomial
family has arbitrary untyped payloads and does not include a bound atom in
a Church numeral handler's payload domain. This is a separate extension,
not an open premise of the polynomial or compiled-grammar theorem.

Verification passed: full build (923 jobs), ordinary and fresh replay of
`Hstar.ClosureTypeCodes` and `Hstar.TypeConstructionExamples`, and axiom
audits using only Lean's standard `propext`, `Classical.choice`, and
`Quot.sound`.

A has three checked characterizations: the specified completed pair
supremum, the unique solution of a finite algebraic specification, and an
explicit finite closed term built from S, K, J, and application. For the
precise statements and terminology, see [A characterizations](a-characterizations.md).
Several named A-generated types are also proved to be closures directly.

A definability is complete (`f88067c`). The finite witness realizes exactly
`Completion.A`, not only a definable upper bound. Its completed dependency
plan is in [a-proof.md](a-proof.md), with reproduction commands and semantic
scope in [a-review.md](a-review.md). Earlier research logs are historical;
they do not describe outstanding premises of the A theorem.

The basic type milestone validates the rules in Pomagma's `types.theory`
using finite SKJ definitions in concrete contextual H* semantics. The corrected
`closures.theory` is authoritative for V and P. Sibling repositories supply
specifications and mathematical context, not build dependencies.

## Completed basic type dependency path

1. Concrete P fixed-point interface and comparison on fixed points.
2. UNIT/BOOL: exact inhabitants, ranges and comparison rules.
3. PROD: constructor certificates, projection reconstruction and BOT raising.
4. MAYBE/SUM: exact constructor covers through arbitrary contexts, tag
   separation, payload merging and output reconstruction.
5. NUUM: operational least fixed point, closure, join preservation and infinity.
6. NUM/SUCC/PRED: finite mutual knot, original FIX leastness, exact range,
   predecessor/successor identity and infinite successor inhabitant.
7. Full source-rule correspondence, DIV/SEMI A bridges, TOP/I/V, and checked
   counterexamples to join preservation for the narrowed casts.

The [type review guide](types-review.md) maps every source rule to checked
statements and gives reproduction commands. [basic-types.md](basic-types.md)
explains the file split and shared patterns; [polymorphic-types.md](polymorphic-types.md)
retains the raw polynomial argument. No open premise remains for these
particular type rules.

**Verification complete:** `lake build`, ordinary and fresh
`lake env leanchecker Hstar.TypeExamples`, and the recorded axiom audit all
passed. The focused UNIT, BOOL, PROD, MAYBE, SUM, NUUM, and NUM modules also
passed fresh replay. The combined audit uses only standard Lean axioms.

There is no remaining proof obligation for this basic-type milestone.
A theorem for arbitrary `A f` is not claimed; the generic closure milestone
above supplies a particular infinite family. General binding and generic
dispatch remain separate questions.

## Completed algebraic characterization of A

`A/Leastness.lean` proves that the composition test and product naturality
force every concrete candidate below the intended A and imply the callback
bound. Admissible-pair inclusion gives equality with the specified
completed supremum. These three clauses are independent. The proposed `A PAIR = A` equation
already follows from the current trailing-argument rule. See
[a-leastness.md](a-leastness.md) for exact hypotheses and review commands.

This completes the finite universal Horn characterization of A in the
concrete observational algebra. The proof uses the existing constructor
rounding theorem. Whether the single pair equation can replace the general
argument-position inequality is a separate question about a smaller
specification; it is not a missing premise of the completed characterization.

Verification passed: full build, ordinary and fresh replay of `Hstar.A.Leastness`
and `Hstar.Counterexamples.ALeastnessEnlargement`, and axiom audits using only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`.

## Shared patterns and future work

The proof guide records the reusable hypotheses and limits of the one-off proofs.
Promising patterns include erasure to SEMI, constructor envelopes, finite
rounding with one shared section, closure of a disambiguator, and deriving
comparison rules from range theorems. The new generic closure theorem does
not itself classify inhabitants or prove generic dispatch.
Avoid identifying all natural values with constructor joins without proof,
and never distribute an arbitrary function over joins in its argument.

The quoting and oracle plan, tasks Q0 to Q9 in [todo.md](todo.md), builds a
model of the proposed pomagma rules for extensional codes and QLESS. See
[quoting-oracle.md](quoting-oracle.md#remaining-proofs).

## Verification and boundaries

Each milestone should provide finite definitions, exact theorem names,
`lake build`, fresh kernel replay, and axiom inspection. No added calculus
axioms or unchecked shortcuts. The SKJ laws on arbitrary completed elements,
comparison with a specified Scott/D∞ model, and equality with the original
Simple/generated candidates remain separate questions. See
[completed-observations.md](completed-observations.md) and the A review guide.
