# Generic-pair audit

The [proposal](a-reduction.md) and
[conjectures](a-reduction-conjectures.md) concern a nominal head machine for
ABIND and its agreement with the finite SKJ implementation of A. The concrete
results use the H* observation quotient and its union completion.

G0.1, G0.3, G0.4, G1–G6, and G8 are proved in the scopes given below.
G0.2 holds for atom-free terms and fails in a live pair. G7's
unrestricted rewrite system and single-pair head grammar are refuted.

## Head rules and contexts

- **G0.1.** `GenericABind.Expr` uses de Bruijn indices for lambda and ABIND.
  `Exposes` introduces fresh names and takes beta before going under a
  lambda with a pending argument. `code_converges_iff` checks both
  directions of SKJ convergence. `BadForward` records a finite structural
  defect. `forwarding_context_iff` identifies these defects with contextual
  noncomparison, and `semiTest_converges_iff` checks the SEMI observation.
- **G0.2.** `GenericABind.local_context_lemma_false` refutes the applicative
  characterization in a live pair. TOP and `s BOT` pass every applicative
  test, even with arbitrary extended arguments. The argument-position test
  `r [·]` converges on TOP and diverges on `s BOT`. An applicative
  characterization for atom-free source terms is
  `GenericABind.closed_context_lemma`.
- **G0.3.** `GenericABind.Less.lam`, `.app`, `.join`, and `.bind`
  prove precongruence for the order defined by all closing contexts.
- **G7.** `GenericABind.lambda_mismatch_contextual_rewrite_unsound`
  refutes the proposed head-mismatch equation under unrestricted
  contextual rewriting. The source is
  `ABIND r s. (λz. r z) (s BOT)`. Inspecting the lambda gives a mismatch
  at rigid z, as checked by `lambda_mismatch_head`. Rewriting the body to
  TOP changes the observation. The prescribed beta-first machine diverges
  on the source and converges on the rewrite.
- **G7 head grammar.** `GenericABind.single_pair_head_grammar_false`
  checks that the unique head of
  `λy. ABIND r s. ABIND t u. y r s t u` retains both pair names.
  `contextual_bind_apply`, `strict_pair_sharing`,
  `contextual_bind_section_head`, and `contextual_bind_argument_section`
  check positive instances of C1.1, C1.3, C3.1, and C3.2. The contextual
  discharge theorems cover C1.2 and the greatest-section and
  greatest-retraction equations. Concrete SKJ equations transfer
  through `SKJA.contextual_order_iff`.

## E1 and G8

- `python3 scripts/generic_pair_search.py --samples 30000 --fuel 45`
  compares the finite structural rules with ten concrete pairs and the
  DIV/TOP upper bound. The sample yielded one missing approximation
  witness, `r (λz. s BOT (s s))`. The field-storing pair in
  `Hstar.ABindFieldBoxes.forgedFieldCallback_top` supplies an exact witness
  and proves the callback is TOP at A. Bounded sampling establishes no
  universal comparison.
- `python3 scripts/generic_pair_search.py --samples 0 --balanced-samples 30000 --depth 5 --fuel 65 --nonlinear --field-boxes`
  classified 30,000 balanced inputs with joins, η-expanded fields, nested
  forwarding calls, and pending arguments. It found zero dominance
  candidates and zero timeouts against 18 sample pairs.
- **G8.1–G8.2.** `Behavior.boxPair_exact`, `Completion.boxPairs_le_A`, and
  `Completion.boxPairs_lt_A` resolve the box family. The callback
  `r (K (s TOP)) BOT` is BOT at every box pair and TOP at the admissible
  lower/K pair. Its trace is absent from the union of box traces.
- **Two-field example.** `Behavior.aBind_boxPairCallback` proves
  `ABIND r s. ⟨r TOP, s BOT⟩ = ⟨TOP, TOP⟩` using literal box pairs. A
  successful callback has a symbolic head replay. When it reaches the
  second field, the pending argument count selects a box wide enough to
  ignore them. The retraction of the same box sends TOP to TOP.
- **G8.3.** `Hstar.adaptivePairAdmissible` is a total Boolean test on
  a depth and two closed finite Böhm trees. It computes a normalizing mask
  and checks the resulting composite by finite η comparison.
  `Hstar.Observation.Completion.A_eq_sSup_adaptivePairs` gives its exact
  completed supremum. There is no external certificate input to that
  family. The historical SKJ enumerator at `a96feb6` uses certificates in its
  separate runtime implementation.

## Closed SKJA adequacy (G3 and G5)

`GenericABind.closed_adequacy` proves both directions for every closed
SKJA term. `GenericABind.dominance` proves G3, and
`GenericABind.callback_adequacy` checks the single-binder comparison.
`GenericABind.replay_and_forwarding` proves concrete-to-generic head replay,
bounded forwarding, and pointwise section coverage by simultaneous
induction on the concrete head cost. Each concrete probe of a balanced
input is covered at no extra cost by a section of one rounded nominal
payload. `admissible_section_profile_cost` replays the concrete retraction
with a virtual union of these payloads, then uses admissibility to select
one payload with a strictly shorter computation on the original tail.

`GenericABind.closed_adequacy_sound` proves the generic-to-concrete half
for every closed SKJA program, including nested and higher-order uses of A.
`GenericABind.observes_concrete` gives the more general soundness theorem
for atom-free extended terms compiled with the concrete binder.
`closed_adequacy_of_extended_comparisons` proves the full closed SKJA
implication with a context lemma for atom-free terms and both mixed
applicative comparisons as premises. One-binder comparisons on pure
arguments alone do not discharge the mixed premises.

`SKJA.converges_finite_choice` retains a successful observation with one
finite join of Boolean-accepted adaptive pairs substituted throughout the
program. `Expr.denote_finite_choice` extends this to arbitrary live
worlds. `Expr.denoteWith_bind_choices` computes each binder as a join of
instances in which both fields use the same pair.
`pair_choice_head_cost` also checks the operational opening step for the
compiled finite join. A successful call selects one pair and leaves a
strictly shorter successful computation of the callback on both fields
and the original pending arguments.
`closed_adequacy_of_assigned_dominance` uses this reduction to derive G5
from dynamic dominance, independently of G0.2. The same premise gives
the closed context lemma, G1 preservation, G2 contextual discharge, and
the converse of the finite forwarding defect test.
`closed_adequacy_of_dynamic_retraction` proves the reverse implication
from just the balanced case in a scoped SKJA machine. Its proof uses
`pair_choice_head_cost` for a constructor call and extends the shared
live assignment only at the fresh name. `dominance_of_dynamic_retraction`
specializes that machine to the pure single-binder G3 comparison.

## Full contextual consequences

`GenericABind.assigned_dominance` extends replay to explicit lambdas,
joins, and pair binders. The compiler uses raw code templates, with a
closed argument retained as one code leaf when substituted under lambda.
Each concrete bracket abstraction call leaves a strictly cheaper
computation of its body. `GenericABind.extended_adequacy` gives both
directions for atom-free extended terms.

`code_order_iff` proves G1 and the three `contextual_discharge_*`
theorems prove G2. `forwarding_context_iff` proves G0.4's forwarding
comparison with arbitrary extended terms. `contextual_cancellation`
and `contextual_retraction_lower_bound` give the lower-bound direction
of the contextual infimum.
`contextual_retraction_join` uses the fact that every test in the exact
finite realization preserves binary joins. `top_le_of_exposes` combines
the tests of a TOP exposure with the tests of a successful closing
context. It gives `contextual_cross_section` and handles the TOP case of
the infimum. `retractionInfimum_of_diverges` handles divergence.

`contextual_retraction_unit_of_balanced` preserves any successful closing
context when a balanced input is replaced by the section of its
retraction. The context has a common concrete code template before and
after replacement. Each probe of the replaced input selects a rounded
payload. If that payload is demanded later, the stored exposure is moved
to the current fresh-name supply and replayed with the original
continuation. `contextual_retraction_unit_closed` combines the balanced,
TOP, and divergent cases for every de Bruijn-closed input, including
inputs with live names. `contextual_retraction_adjunction` combines this
unit with cancellation to give the pointwise Galois insertion.
`retractionInfimum` follows from the unit. `retraction_top_of_no_section_upper_bound` checks the empty
case, and `greatest_left_inverse_pointwise` gives pointwise maximality
among contextual left inverses.

`genericA_contextual_eq` gives the finite representative used for G6.
The `genericA_horn_*` theorems give the three contextual Horn laws and
the derived callback bound. `genericA_representative_spec` characterizes
the concrete representatives by the three-clause `ASpec`, using
`Behavior.a_tfae`.

## Operational characterization and the open unit

`a_tfae_operational` adds the head machine's convergence on all finite
SKJ stacks to the three characterizations of A. The empty stack is
included. `Completion.A_eq_sSup_exactPairs` gives the specified completed
supremum over exact pairs. `Completion.A_eq_sSup_safePairs` restricts it to
`(retraction n tests, pack n)`, where each test kills every section
image. `Completion.A_eq_sSup_plannedPairs` restricts the tests further to
arity probes and recursive forwarding probes from
`callback_planned_approximation`. The empty trace uses the width-zero pair
with no tests. `Behavior.eq_aConstructor_iff_aTheory_exact` restricts the
Horn inclusion premise to exact cancellation.

`contextual_retract_wrap_spine` proves the local open comparison

```text
r_b (λz₁…zₖ. M F₁…Fₗ) ⊑ν r_b (λz₁…zₖ. s_a (r_a M) F₁…Fₗ).
```

The head and fields may use the displayed binders and additional ambient
variables. Name or arity mismatch on the right raises the result to TOP.
In the matching case, a faulty field raises TOP. When all fields pass
the forwarding test in a concrete assignment, they are bounded by the
corresponding variables. Monotonicity bounds the left operand by the
head with all spine variables set to TOP. The literal-spine equation
puts the retraction of this rounded head below the right result.
For the rigid operand `M = z` with field `z`, the bound-head fast path
makes both sides TOP. An inner cancellation inside a nested retraction
holds by `contextual_cancellation` and application congruence.

Concrete assigned dominance cannot be applied directly to the open
unit. Under the exact assignment `r = decode 0`, `s = pack 0`, with
`x = TOP`, the application `s (r x) BOT` is BOT and `x BOT` is TOP.

For `xs.length ≤ n`, `packed_stack_ne_bot` proves that applying
`pack n x` to the pending stack still converges. If the stack is nonempty,
`decode_packed_stack_eq_top` proves that the same-width decoder returns
TOP. The global open unit is proved below by a generic replay instead.

## The recursive A term

`Term.aConstructor` uses the recursive term with 18,924 expanded SKJ
leaves. `AConstructor.term_eq_A` identifies the embedded denotation with the
specified completed supremum. The term uses the operational least fixed
point of `operatorTerm`. The contract `embed_widths_le_iff` works against
arbitrary completed upper bounds of the width instances.

At width n, the retraction joins the decoder, the arity test
`λu. DIV (u TOP … TOP BOT)`, and one forwarding test per field.
`ABindFieldBoxes.arity_test_le` bounds all padded arity tests by that
single test. A forwarding test applies the recursive argument to a
callback receiving one pair `(r',s')`. The callback supplies `s' BOT`
in the selected field and uses `r'` to inspect it. Admissibility of
`(r',s')` gives `r' (s' BOT) = BOT` on an unmodified section.
`AConstructor.retract_exact` therefore proves exactness at every width when
the recursive argument lies below A.

For the reverse comparison, a behavior containing all its own width
instances bounds A by `A_le_embed_of_widths`. The induction
`plannedTest_le` replaces a forwarding discriminator for `pack m BOT`
by the width-m retraction. The same inner pair supplies the field and
its discriminator. The arity case uses `arity_test_le`.
The telescope program generates widths using an inner least fixed point.
The outer least fixed point implements forwarding recursion. The two
hard callbacks reach TOP at unfoldings one and two, respectively, by
`boxFamilyTest_stage_one` and `forgedFieldCallback_stage_two`.

```sh
lake build Hstar.Archive.AConstructorExamples
lake env leanchecker --fresh Hstar.Archive.AConstructorExamples
lake env lean --run scripts/paper_stats.lean
```

The library build, `lake test`, ordinary replay of
`Hstar.Archive.AConstructorExamples`, and fresh replay of `Hstar` passed.
The headline axiom audit lists `propext`, `Classical.choice`, and
`Quot.sound` for `AConstructor.term_eq_A`.

## Scoped readback of a marked call

`Exposes.readback_le` reads back any atom-headed exposure below the
original program in an arbitrary ambient rigid environment. The leading
lambdas capture their own fresh names. A pair opened along that branch is
retained by one shared live assignment. A nested retraction's selected
payload is rounded just at the binders of its inspected operand.

In `contextual_retract_cut_unit`, an operand exposes an opaque rigid
marker with a pending operand and fields. Interpret the marker as
`λx. s_a (r_a x)`, with its name distinct from the binders of the
exposure. Inside the inspecting retraction, a contextual lower
approximation removes that occurrence of the wrapper. It reconstructs
the lambdas of the exposed spine and keeps the ambient rigid environment
unchanged. The prefix leading to the exposure may include nested
retractions and pair openings. A sample prefix
`λz. A r' s'. r' (λy. s' (d z z) y)` opens a local pair, returns its
payload, and exposes the opaque marker `d` with two occurrences of
the enclosing rigid `z`.

`contextual_retract_bare_unit` covers an inspecting operand that exposes
the opaque marker with an empty stack. Reading the unit function back
adds one lambda and supplies no corresponding forwarding argument.
The inspecting retraction therefore yields TOP.

`contextual_open_unit_iff` reduces the open unit to comparing the closed
identity and unit functions in arbitrary closing contexts. It gives the
observer one shared function argument, including under its binders.

For the global unit, decompose a successful run with the marker
interpreted as identity at its first forced marked call. Replay the
enclosing observation after taking the local comparison, with fewer
forced marked calls. The continuation must account for ordinary head
convergence and forwarding defects as well as retraction inspection.
A raw mismatch on an ambient rigid cannot be used as an open rewrite
(`lambda_mismatch_contextual_rewrite_unsound`).

## The open unit (N4)

`contextual_open_unit` proves

```text
Less (n := 1) (.var 0) (s_a (r_a (.var 0)))       -- I ⊑ν s ∘ r
```

for every live pair `a`. By `contextual_open_unit_iff` it suffices to prove
`contextual_identity_le_unit`, which compares the closed terms `λx. x` and
`λx. s (r x)` in every closing context. The context may mention the pair.

The proof follows a successful source run in which the marked positions
hold the identity. `Marked a` relates the source to the target, in which
the same positions hold `unitAt a`. `Exposes.openUnit` proves
`ExposesMotive` by induction on the source run, with three conclusions.

- `TopGoal` is operational. At the top level a marked call becomes the
  section head `s (r y) ys`, which converges at once.
- `InspGoal` compares readbacks inside a stack of inspection frames
  `r_b (λ z₁ … z_k. [·]) args` (`Frame`). Names opened by the frames are
  read back as the variables they bind (`ReadOK`, `RigidLike`). A marked
  call uses `contextual_retract_wrap_spine` (`frame_wrap_unit`).
- `ForwardGoal` carries a forwarding defect. Its target is a contextual
  TOP for the field with its binder replaced by a fresh test section.

A head rejected in the source is transferred by running its readback,
reopened inside the frames, to TOP (`Frame.insp_exposes_top`,
`Head.readback_exposes_reject`). A forwarding defect is transferred
through `fresh_section_test_iff` (`forward_badForward`,
`forward_exposes_top`). Ordinary steps reuse the semantic step equations
of `Exposes.readback_le`. No closing substitution is used, so
`closed_instance_lemma_false` does not apply.

Corollaries: `contextual_unit` (`M ⊑ν s (r M)` for open `M`),
`contextual_retraction_adjunction_open`, `retraction_infimum_open`,
`greatest_left_inverse_open`, and `admissible_unit_observation`. For every
behavior `f` of D, if `f r s I` converges for some admissible pair, then
`f r' s' (s' ∘ r')` converges for some admissible pair.

```sh
lake build Hstar.GenericABind.OpenUnit Hstar.Archive.GenericABindTraces
lake env leanchecker --fresh Hstar.Archive.GenericABindTraces
```

## Nominal traces and the shared-pair unit test

`less_iff_nominalTraceLess` characterizes `Less` at every de Bruijn
depth by finite traces. A trace is a closed SKJ test applied to a finite
list of named atoms and the lambda-closed subject. The compiler turns
each closing context into such a trace with the same concrete denotation
under every assignment. The subject is passed once and can be copied by
the test. Both fields of every live pair retain one assignment.

`contextual_open_unit_iff_pair_observations` restates N4 using one
three-argument concrete observer. For every closed SKJ behavior `f`,
if `f r s I` converges for an admissible pair, some admissible pair
`(r', s')` must make `f r' s' (s' ∘ r')` converge. The proof fixes
every other named atom while replacing the distinguished pair.
`contextual_open_unit_iff_finite_observers` further restricts `f` to
finite Böhm trees. One finite approximant retains the source observation
on the shared pair, and its lower bound applies to every replacement.
`admissible_unit_observation` answers it positively, from N4.

## Closed-instance principle refuted

`closed_instance_lemma_false` gives explicit expressions at depth one.
For any live pair `(r,s)`, take

```text
t(z) = r (λy. s BOT z)
u(z) = s BOT z
C[·] = r (λz. [·]).
```

When a closed substitution for `z` diverges, `t` is contextually bottom.
When it converges, `u` is contextually TOP by
`contextual_section_closed_field_top`. A retraction matching the latter
spine must check its first extra field against a fresh binder. The
closed field has a successful exposure with a head other than that
binder. Only terminal TOP and forwarding defects can consume extra
fresh names in this replay.

In `C[t]`, the inner inspection checks the outer rigid variable against
a different fresh binder and raises TOP. In `C[u]`, that field forwards
the binder captured by C, and cancellation reads back BOT. Thus every
closing substitution compares at the hole, and C separates the open
expressions. The unit `z ⊑ν s (r z)` still needs its own proof.

## Exact approximation (G4)
`GenericABind.callback_exact_approximation` gives a single concrete SKJ
pair with `r ∘ s = I` for every successful derivation of a pure SKJ
callback and pending SKJ arguments. It uses the section
`λx a₁…aₙ k. k x a₁…aₙ` from
`ABindFieldBoxes.pack`. A decoder selects x after feeding the first n
slots TOP. An arity test kills an unmodified section by placing BOT in
its selector slot. A forwarding test selects one field and applies a
discriminator that kills the original value of that field.
`retraction_exact` permits a finite join of all these tests with the
decoder. `Exposes.field_plan` constructs the tests by mutual induction
on head exposure and forwarding failure. The plan permits arbitrary
pending arguments and remains valid when other tests are added. Distinct
label widths separate the arity clocks, and all tests accumulated for
one name go into the same retraction. The exactness proof is uniform in
the payload, including programs that use both pair fields.

The G4 result uses the checked structural forwarding relation.
`semiTest_contextual_cases` identifies its outcome with the contextual
SEMI result. The generalized replay handles nested
binders by applying `aBind_instance_le` to the exact pair selected for the
fresh name.

`code_order_reflects` checks the direction from the extended order to
H* in G1. For G3, `retraction_balanced_upper` checks the concrete upper
bound with the actual SEMI test and arbitrary payload and forwarding
programs. `retraction_join_trace_bound` handles a finite join of bounded
section images with one shared admissible pair. `retraction_trace_separation`
extracts one input trace whose presence in `s x` entails the desired
output trace of x. The costed virtual-union proof combines the head
cases while retaining a decreasing measure.

For G0.4, `retract_strict_head`, `retract_section_head`,
`retract_other_section_head`, and `retract_join_head` check strictness,
cancellation, cross-name rejection, and distribution with arbitrary
pending stacks. `fresh_section_test_iff` proves that replacing a rigid
target throughout a well-scoped term by the section of BOT of a fresh
pair and applying that pair's retraction converges exactly when there is
a finite structural defect. Other pair names may be live in the term,
and the proof permits nested binders. `BadForward.not_less_var` uses
the test as a closing context to refute comparison with a free
variable whenever there is a finite structural defect.
`semiTest_converges_iff` checks the same test with a fresh ABIND.
`BadForward.concrete_semi_top` gives one exact assignment to all live
pairs under which the concrete SKJ SEMI applied to the abstraction and
BOT returns TOP. `forwarding_context_iff` proves the converse.

`dominance_of_balanced_retraction` reduces G3 to
`BalancedRetractionStep`. The reduction preserves the pending concrete
argument stack and uses strictness to obtain a smaller successful
computation of the retraction argument. That supplies a generic exposure
of the bare argument. The remaining exposures are all balanced and have
no finite forwarding defect. The virtual-union proof extracts a
payload that succeeds with the original continuation.

`admissible_payload_cover_cost` proves strict cost descent for any
symbolic input uniformly bounded by the section of a finite join of
payload variables. It identifies those variables in spine inversion and
uses a common join to recover the original argument bounds. The cost
theorem retains the original continuation and allows nonlinear
retractions. `dominance_of_payload_coverage` gives an earlier sufficient
premise in terms of a finite template retaining the original input's
bounded demands.

`closed_adequacy_of_dynamic_payload_coverage` gives the corresponding
reduction for full G5. Each projected payload can extend the live
assignment along the path that exposes it. The checked cover
constructions handle literal sections, inputs with no head, joins,
finite constructor choices, and nested retractions with an empty
pending stack. The nested construction substitutes child templates into
the original symbolic retraction call, preserving its cost. The full
proof uses pointwise coverage.

`HeadExposure.eta_replay` relates a pure symbolic head trace with fresh
arguments to a nominal exposure. It accounts for exactly the suffix
consumed by η expansion. For retraction-free symbolic inputs,
`retraction_free_forwarding_iff` identifies absence of finite defects
with concrete comparison under every assignment.
`retraction_free_section_cost` retains each concrete probe of a balanced
input with the section of one rounded payload at no greater head cost.
A nonlinear retraction may use several such probes in one computation.
`admissible_section_profile_cost` combines their payloads at the cost
needed for the smaller-payload induction.

`discharge_unused_both_head`, `discharge_unused_retraction_head`, and
`discharge_unused_section_head` prove G2 head comparisons for pure
callbacks with pure pending arguments. `callback_div_top_bound` and
`compose_binder_probe_iff` prove the corresponding pure head instances
of H1 and H2 in G6.

## Review commands

```sh
lake test
lake env leanchecker --fresh Hstar.Archive.GenericABindTraces
lake env leanchecker --fresh Hstar.GenericABind.Adequacy
lake env leanchecker --fresh Hstar.GenericABind.Approximation
lake env leanchecker --fresh Hstar.GenericABind.Soundness
lake env leanchecker --fresh Hstar.GenericABind.Counterexamples
lake env leanchecker --fresh Hstar.GenericABind.FreshSection
lake env leanchecker --fresh Hstar.Archive.GenericABindForwarding
lake env leanchecker --fresh Hstar.GenericABind.Dominance
lake env leanchecker --fresh Hstar.Archive.GenericABindDischarge
lake env leanchecker --fresh Hstar.Archive.GenericABindHorn
lake env leanchecker --fresh Hstar.GenericABind.Relabel
lake env leanchecker --fresh Hstar.GenericABind.AssignedLaws
lake env leanchecker --fresh Hstar.GenericABind.ChoiceClock
lake env leanchecker --fresh Hstar.Archive.GenericABindPayloadCoverage
lake env leanchecker --fresh Hstar.Archive.GenericABindPayloadComposition
lake env leanchecker --fresh Hstar.Archive.GenericABindPureForwarding
lake env leanchecker --fresh Hstar.GenericABind.Complete
lake env leanchecker --fresh Hstar.Archive.GenericABindCharacterization
lake env leanchecker --fresh Hstar.GenericABind.ContextualLaws
lake env leanchecker --fresh Hstar.GenericABind.RetractionOrder
lake env leanchecker --fresh Hstar.Archive.GenericABindInfimum
lake env leanchecker --fresh Hstar.Counterexamples.GenericABindClosedInstances
lake env leanchecker --fresh Hstar.GenericABind.ScopedReadback
lake env leanchecker --fresh Hstar.GenericABind.UnitContext
lake env leanchecker --fresh Hstar.GenericABind.FastPaths
lake env leanchecker --fresh Hstar.GenericABind.ReducerLaws
lake env leanchecker --fresh Hstar.A.BindBoxes
lake env leanchecker --fresh Hstar.A.BindFieldBoxes
python3 scripts/generic_pair_search.py --samples 30000 --fuel 45
```

`Test/Headlines.lean` pins the statements and axiom dependencies.
