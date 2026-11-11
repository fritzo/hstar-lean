# Conjectures for the generic-pair semantics of ABIND

These are the resolved conjectures for the semantics proposed in
[a-reduction.md](a-reduction.md). Its §2 defines the extended syntax with
`ABIND r s. M` as a binder, call-by-name head reduction, and the
generic-pair rules for r and s. Pomagma's
`../pomagma-private/doc/type_constructor_design.md` cites these IDs in its
rule table, so do not renumber them. The checked claims C1–C6 are in
[a-reduction-audit.md](a-reduction-audit.md), and older links to anchors in
this file refer to that audit.

Status labels follow [ideas.md](ideas.md). The
[generic-pair audit](generic-abind-audit.md) lists checked statements
and refutations. The text below preserves the proposal
and its IDs.

## Target

**G5 (generic pair).** For every closed SKJA term M, i.e. SKJ with A as an
atom,

```text
M with A := λf. ABIND r s. f r s converges under the generic-pair rules
   ⟺   M with A := Atm converges in H*.
```

Scope: G5 compares closed terms in which r and s occur only bound by
ABIND. It assigns no H* meaning to free r or s. "Converges under the
generic-pair rules" is the may-convergence of head reduction in
a-reduction.md §2.

## Dependency plan

```text
G4 structural approximation (checked) ─> G5 generic-to-concrete (checked)
Pointwise section coverage (checked) ───> G3 and G5 concrete-to-generic (checked)
Assigned dominance (checked) ──────────> G0.2 closed, G0.4 forwarding and infimum
                           └───────────> G1 preservation, G2 contextual
G0.2 live and G7 unrestricted rewriting and single-binder grammar (refuted)
G6 Horn clauses and representative (checked)   G8 boxes and adaptive family (checked)
E1 bounded search (run)
```

## E1. Prototype and counterexample search

**Experiment run.** See [the audit](generic-abind-audit.md#e1-and-g8).
The original task was to implement generic-pair head reduction with bounded
fuel, including the forwarding obligations, in a script. Compare
`ABIND r s. f r s x₁…xₙ` with:

- **lower bounds:** `f r′ s′ x₁…xₙ` for small admissible SKJ pairs, e.g. `(I,I)`, `(DIV,BOT)`, `(BOT,TOP)`, and the box pairs `(r_k, s_k)`;
- **upper bounds:** `f DIV TOP x₁…xₙ` (H1) and the laws pinned in `Test/Headlines.lean`.

Search adversarial bodies:

- bodies that measure the arity of `s x` and forge an image of s;
- bodies that η-expand or reorder the arguments of s-headed terms;
- bodies that apply r or s to themselves or to each other;
- bodies that place r and s in correlated argument positions (stuck forms).

A body for which the generic pair converges but no admissible pair is found
is a candidate counterexample to G4. Bounded search failure is not a proof.
A convincing candidate needs an upper-bound argument for A, e.g. through
H1–H3.

## G0. Metatheory

**G0.1 (head reduction).** Define the extended syntax, α-equivalence for
bound pairs, and nondeterministic call-by-name head reduction, including
extrusion, the r table, and forwarding obligations. Prove that on closed
SKJ terms this convergence equals the existing SKJ convergence after
compilation. *Hunch:* routine, since no binder is ever created from an SKJ
term.

`GenericABind.code_converges_iff` checks the SKJ bridge for the head machine
with finite structural forwarding defects. Agreement of that check with
contextual SEMI belongs to G0.4.
`GenericABind.converges_rebase_iff` checks independence of the fresh supply.

**G0.2 (context lemma).** Applicative contexts `[·] N₁ … N_k`, with closed
arguments in the extended syntax, suffice for the extended observational
order ⊑ₓ.

`GenericABind.local_context_lemma_false` refutes this in a live pair's scope.
`GenericABind.closed_context_lemma` proves it for atom-free source terms.
The checked implication from applicative to contextual order requires
only that the right-hand term be atom-free.

**G0.3 (precongruence).** ⊑ₓ is preserved by λ, by application in both
positions, by join, and by ABIND.

Proved for full closing contexts by `GenericABind.Less.lam`, `.app`, `.join`,
and `.bind`.

**G0.4 (characterisation of r).** For every closed M in the extended syntax,
`r M ≃ ⊓{x | M ⊑ s x}`, and TOP if the set is empty. In particular:

- `r (s x) ≃ x`;
- r is strict and monotone, and preserves binary joins;
- r applied to another pair's section gives TOP.

Part of the task is to fix ⊑ in `M ⊑ s x` so that it agrees with the
operational clauses. That means ⊑ₓ, in which only r can tell s apart from a
free variable. The forwarding obligation `SEMI (λzᵢ. Nᵢ[TOP/zⱼ]) BOT` must
decide `Nᵢ ⊑ zᵢ` correctly even when Nᵢ itself contains r and s.

`GenericABind.fresh_section_test_iff` proves that the nominal program
using a fresh pair and its section of BOT converges exactly when there
is a finite structural defect. `GenericABind.BadForward.not_less_var`
shows that every such defect gives a contextual counterexample to
comparison with the free variable. `GenericABind.semiTest_converges_iff`
checks the test expressed using ABIND itself.
`GenericABind.BadForward.concrete_semi_top` gives a concrete SKJ SEMI
rejection under one exact assignment to the live pairs. The converse
for retraction-free symbolic programs is
`GenericABind.retraction_free_forwarding_iff`.
`GenericABind.forwarding_context_iff` proves the comparison for arbitrary
extended terms, including nested retractions.
`GenericABind.semiTest_contextual_cases` gives contextual equality with
BOT when the forwarding comparison holds and TOP when it fails.
`GenericABind.semiTest_eq_rawSemi` relates this program to the
concrete SKJ implementation of SEMI.
`GenericABind.contextual_cancellation` proves cancellation,
`GenericABind.contextual_retraction_bottom` proves strictness,
`GenericABind.contextual_retraction_join` proves binary join preservation,
and `GenericABind.contextual_cross_section` proves cross-name mismatch.
Contextual monotonicity follows from precongruence.
`GenericABind.retractionInfimum` proves the full infimum characterization
for all de Bruijn-closed inputs, including inputs with live names.
`GenericABind.retraction_top_of_no_section_upper_bound` gives the empty
case. The balanced case uses `contextual_retraction_unit_of_balanced` to
replace the input by the section of its retraction in a closing context.

## G1. Conservativity

**Proved** by `GenericABind.code_order_iff`.

For closed SKJ terms M and N, `M ⊑ₓ N ⟺ M ⊑ N` in H* (`Behavior` order).
The direction ⇐ is the hard one. Contexts may supply r and s to M and N,
and r is not λ-definable from s, because a λ-term cannot test whether a
head is s. A natural approach treats s as a free variable, so that H* is
closed under substitution of open terms. The difficulty is that r inspects
whether a head is s.

G1 is not needed for the statement of G5. It is needed to use H* equations
between SKJ subterms, such as the existing A laws, inside generic
reductions.

## G2. Discharge

**Proved** by `GenericABind.contextual_discharge_both`,
`GenericABind.contextual_discharge_retraction`, and
`GenericABind.contextual_discharge_section`.

```text
ABIND r s. M ≃ M              if r, s ∉ FV(M)
ABIND r s. M ≃ M[TOP/s]       if r ∉ FV(M)
ABIND r s. M ≃ M[DIV/r]       if s ∉ FV(M)
```

These are a.theory laws for A, so under G5 they follow from
`aBind_constant` and its greatest-section and greatest-retraction
relatives. G2 asks for them directly in ⊑ₓ, so that the reducer may
discharge binders before G5 is proved. *Checked by hand, informally:*
without r, every s-headed term converges in every applicative context and
so behaves as TOP. Without s, r only receives terms with a different head,
so it acts as DIV. Other pairs' r′ and s′ may still occur: for example
`r′ (s x) = TOP = r′ TOP`.

`GenericABind.discharge_unused_both_head`,
`discharge_unused_retraction_head`, and `discharge_unused_section_head`
check all three head comparisons for a pure body or one-field pure
callback with pure pending arguments.

## G3. Dominance

**Proved** by `GenericABind.dominance`. Bounded probes of a balanced input
are covered pointwise by sections of rounded payloads. The retraction is
replayed against their virtual union, and admissibility selects a payload
with a strictly shorter successful computation on the original tail.

For every admissible SKJ pair (r′, s′) and every SKJ f and x₁…xₙ: if
`f r′ s′ x₁…xₙ` converges, then `ABIND r s. f r s x₁…xₙ` converges under the
generic-pair rules. Equivalently, A is below the generic interpretation.

`GenericABind.dominance_of_balanced_retraction` checks the reduction to
`BalancedRetractionStep`. Every remaining state is a successful concrete
retraction call. Its generic input exposes a balanced section, every
generic exposure matches that section, and no forwarding test fails.
The literal cancellation case has already been discharged.
`GenericABind.balanced_retraction_of_payload_coverage` discharges the
cost descent when the input has a finite symbolic payload cover that
retains its concrete demands.

Suggested proof: a simulation relating a generic term b to SKJ terms below
`b[r′/r, s′/s]`, by induction on the SKJ convergence derivation. Each
generic step is an upper bound of the interpreted step:

- cancellation corresponds to `r′ (s′ x) ⊑ x`;
- a forwarding obligation that yields BOT corresponds to `Nᵢ ⊑ zᵢ`;
- raising to TOP is trivially an upper bound;
- η is respected on both sides.

The key fact needed is that substitution preserves unsolvability, extended
to the generic rules: if `b[r′/r, s′/s]` converges, then b converges.

## G4. Approximation

**Proved for the structural machine** by
`GenericABind.callback_exact_approximation`. The witness is one exact pair.
The forwarding characterization connecting this machine to the SEMI
obligation is part of G0.4.

For every SKJ f and x₁…xₙ: if `ABIND r s. f r s x₁…xₙ` converges under the
generic-pair rules, then some admissible SKJ pair (r′, s′) makes
`f r′ s′ x₁…xₙ` converge. With G0.2 and the head rule, this places the generic
interpretation below A in SKJA contexts.

This is expected to be the hard step. Suggested route:

1. Take a finite successful generic reduction.
2. Replace s by an SKJ marker that is fresh relative to f and to the
   observation, large enough that f cannot forge it within the observed
   depth.
3. Replace r by an SKJ retraction that recognises marker images up to finite
   η, counts arguments with a clock, and raises to TOP otherwise.
4. Prove `r′ ∘ s′ ⊑ I`, and that the SKJ run simulates the generic run.

Generalise the construction behind `Hereditary.closure_raw`
(see [hereditary-casts.md](hereditary-casts.md)) from typed bodies to
arbitrary bodies. Masks from the definability proof may be needed to make
the SKJ comparison finite.

## G5. Generic pair

**Proved for the structural machine** by `GenericABind.closed_adequacy`
for every closed SKJA term. `GenericABind.callback_adequacy` is the
single-binder comparison on pure SKJ callbacks and arguments.
`GenericABind.semiTest_contextual_cases` identifies the structural
forwarding obligations with the contextual SEMI results.

`GenericABind.single_binder_adequacy` gives the single-binder conclusion
from G3 and G4 as stated. The earlier compositional route used mixed
extended comparisons in `GenericABind.closed_adequacy_of_extended_comparisons`.
`GenericABind.closed_adequacy_sound` proves the generic-to-concrete
direction for the structural machine without these premises.
`GenericABind.closed_adequacy_of_assigned_dominance` reduces the reverse
direction to dynamic dominance under finite choices and avoids an
applicative context lemma.
`GenericABind.closed_adequacy_of_dynamic_payload_coverage` sharpens the
reverse implication to one local premise on balanced retraction states.

## G6. Horn-clause route (alternative to G4)

**The clauses and representability are proved.**
`GenericABind.genericA_contextual_eq` gives a finite SKJ representative.
`genericA_horn_callback`, `genericA_horn_composition`,
`genericA_horn_argument`, and `genericA_horn_admissible` prove the four
contextual laws. `genericA_representative_spec` applies `Behavior.a_tfae`
to characterize the representatives. These proofs use exact finite
realization and assigned dominance.

Show that the generic interpretation `λf. ABIND r s. f r s` satisfies the
paper's four Horn clauses, then apply `Behavior.a_tfae`.

- **H1** (`a f ⊑ f DIV TOP`): substitute TOP for s, an upper bound, then
  apply G2.
- **H2** (`a B = I`): `ABIND r s. r ∘ s = I`, by cancellation and G2.
- **H3** (`a (λr s. g (f r s)) ⊑ g (a f)`): identifying the pairs of
  separate copies only lowers results, since
  `x = r (s x) ⊑ r (s′ x) = TOP`.
- **H4**: this is G3.

`GenericABind.callback_div_top_bound` checks H1 at pure callbacks and
pending arguments. `GenericABind.compose_binder_probe_iff` checks H2 at
pure pending arguments.


## G7. Reducer laws

**Refuted as an unrestricted contextual rewrite system.** In a lambda
inspection `r z` sees a rigid variable and gives TOP. Under beta that
variable can be `s BOT`, which makes the original expression BOT. See
`GenericABind.lambda_mismatch_contextual_rewrite_unsound`. An operational
head rule can respect this distinction by taking beta with the pending
argument first.

Given G5, prove that every rule marked "equation under G5" in the design
doc's rule table is an observational equation. In particular:

- **Normal forms.** Every closed term of the extended syntax with a head
  normal form reduces to `λz₁…zₙ. h N₁…N_k` or to `λz₁…zₙ. ABIND r s. y N₁…N_k`, where y is a
  variable and both r and s occur in N₁…N_k. The literal single-pair
  grammar is **refuted** by `GenericABind.single_pair_head_grammar_false`.
  The unique exposed spine of `λy. ABIND r s. ABIND t u. y r s t u`
  retains both pair names.
- **Old laws as instances.** Re-derive C1.1–C1.3, C3.1, C3.2, fusion, T2.4
  and the a.theory laws from the rules. The checked contextual instances
  include `contextual_bind_apply`, `strict_pair_sharing`,
  `contextual_bind_section_head`, `contextual_bind_argument_section`,
  the discharge equations, and `genericA_horn_composition`.
  `SKJA.contextual_order_iff` transfers concrete SKJA equations for A
  into the extended order in both directions. The checked T2.4 theorem
  covers its indexed word fragment.

## G8. Small families (side track; the paper's Problem 6)

**G8.1.** The box pairs `s_k x = λz₁…z_k. z_k x` and `r_k b = b TOP … TOP I`,
with k − 1 copies of TOP, satisfy `r_k ∘ s_k = I`. Their join
`⊔_k ⟨r_k, s_k⟩` therefore lies below A. **Proved** by `boxPair_exact` and
`boxPairs_le_A`.

**G8.2. Proved** by `boxPairs_lt_A`. The callback `r (K (s TOP)) BOT`
diverges on every box and succeeds at the lower/K pair.

**G8.3. Proved for decidable indexing.** Is there an explicit, decidable
SKJ family of pairs, with arity clocks and finite η-checks, whose join
equals A without certificates? A
uniform construction proving G4 could give a simpler family. Decidable
indexing without certificate input is already supplied by
`adaptivePairAdmissible` and `A_eq_sSup_adaptivePairs`. Their synthesis
constructs the masks and checks the computed composite by finite η
comparison. The separate finite SKJ enumerator uses certificates at runtime.

## Two-field box example

**`ABIND r s. ⟨r TOP, s BOT⟩ = ⟨TOP, TOP⟩`. Proved** by
`aBind_boxPairCallback`. Symbolic head replay supplies one box width for
each successful observation of the pair.
