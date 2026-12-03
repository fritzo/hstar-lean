# Remaining proof tasks

Please move proofs / refutations out of this file once resolved.
This file should contain only remaining tasks.
Never change these directions.

## Generic pair obligations from the paper

These support Section `sec:generic` of `papers/acombinator/main.tex`.
Checked results are in the [generic-pair audit](generic-abind-audit.md)
and the [reducer contracts](a-reduction-conjectures.md). Statements use
`GenericABind.Less` (written ⊑ν), which quantifies over all closing
contexts, including contexts that mention live names.

## A simpler recursive definition of A

**AS3 (field test by projection).** `ASimpleIdentity.term_eq_A` proves the
identity-seeded definition in [a-simple.md](a-simple.md). Prove or refute
the `simple` variant, which checks a field by `r' (snd (r (u (s' BOT))))`
instead of passing `K r'` as the selector. One nested case is missing
within fuel 300,000.

**AS4 (TOP in the decoder).** The decoder `r (u TOP) K` rejects a head
with a narrower selector by placing TOP in its selector slot. Prove that
this TOP is necessary, for example by refuting the variant with `BOT` (or
with a fresh marker) in its place, or find a smaller term without it.
Either answer sharpens the claim that the type checker needs only
pairing, recursion and join.

**AS6 (Pomagma derives soundness of its definition).** The soundness half
`Afp ⊑ A` uses only the pair projections, the head rule, strictness, and
fixed-point induction. Check that Pomagma's `a.theory` rules derive it,
for example from the widening law and the `⟨I, I⟩` instance of the
admissible-pair rule. Completeness, `A ⊑ Afp`, is not expected to follow
from the rules.

## Generic pair reducer obligations from Pomagma

**N7 (recursive scoped matching readback).** A finite join of inspected
responses is insufficient in general, even with no ambient head or local
pair openings. An exact recursive readback would need to retain the
unbounded alternatives and their scopes. See
[open inspection](a-reduction-conjectures.md#inspection-of-open-operands-n7).

## Types and polymorphism

**T3.5 (payload codes).** Prove or refute closure of `Hereditary.codeRaw t`
for codes whose payload atom `any` occurs only positively and which have
arguments of atom type, starting with Church lists
`(any -> a -> a) -> a -> a`. `codeRaw_of_readback` reduces closure, join
preservation and coverage to a finite code-typed readback, and
`codeRaw_isClosure_of_density` reduces closure to density attainment.
`boox_not_attained` rules out one attaining assignment in general.
`app_top_top` splits the lower bound into payload TOPs, which
TOP-feeding density should handle, and misuse TOPs. The open step is a
ranked tagged probe with the identity at `any` that rejects nested
misuse. See
[hereditary casts](hereditary-casts.md#codes-with-payload-atoms).

**T4.1 (mixed composition).** Give structural criteria or counterexamples
for composing arrow and polynomial codes and for composing recursive μ
codes. Use `IsClosure.comp_isClosure_iff_preserves_fixed` to reduce the
closure condition to preservation of the inner cast's fixed points.

**T4.2 (typing soundness).** Specify a cast-inserting term translation for
System F through V, and prove
`Γ ⊢ a : A ⇒ ⟦A⟧ ⟦a⟧ = ⟦a⟧`, including its environment and substitution
contracts.

**T4.3 (no universal retraction).** Prove or refute nonexistence of a
behavior p in the concrete contextual quotient satisfying

```text
p p = p
∀ x, p x ∘ p x = p x
∀ x, x ∘ x = x → p x = x.
```

## SKJA cast and fixed-point rules

Checked in Lean. The four constructor equations, BOOX lower-bound
sequent, W, CI, WB, and Y instances, fixed-point composition laws, and
NUM invariant have named counterparts in `Hstar.Observation.Behavior`.
[Exact clauses and theorem names](pomagma-rules.md#h-skja-constructor-and-fixed-point-rules-of-2026-11-23)

## Search soundness premises

See the [search soundness audit](search-soundness.md) for the checked
contracts and their connection to Pomagma's lambda-join search design.

**S2.2 (Pomagma annotation correspondence).** Emit or infer binding,
observer, and scoped-occurrence certificates for the actual Sudoku
program encoding. Prove that erasure and certified paths correspond to
the reducer terms. Reuse the checked ten-argument peer shape and
nested continuation certificates.

**S4 (structural characterization beyond Church pairs).** Characterize
`UniversallyAdditive` pairs structurally through conjunctions of
distinguishing observations across copies. Seek a necessary and
sufficient condition relating mixed-choice tests to uniform killability.
The checked starting points are `not_universallyAdditive_iff` and
`pair_universallyAdditive_iff`.

## Quoting and the oracle

These tasks support the rule sets proposed in pomagma-private's
`doc/oracle_design.md`. Exact Lean targets, routes and dependencies are in
[quoting-oracle.md](quoting-oracle.md#remaining-proofs).

**Done:** Q0 (notation), Q1 (extensional codes `QT`), Q2 (QLESS on `QT`
codes), Q3 (SEMI answers), Q4 (`CODE1` is not idempotent, so `CODE` is its
closure; `QLESS_CODE`), Q5 for oracle.theory (`Pomagma/Oracle.lean`), Q7
for NORM alone (`Archive/Norm.lean`).

**Q6 (transfer of the existing theories).** Done: instance-wise identities,
monotonicity, Y and V induction, BOT and TOP reflection, SEMI case splits,
`CLOSED APP`. TOP is not compact (`not_compact_top`), but the TOP rule holds
by pointwise extensionality. Finite-type case splits hold for every closure
with finitely many fixed points (`rule_finite_type`), and every reflection
rule of order.theory holds. NLESS contrapositives hold classically.
Type extensionality holds for every closure
(`rule_type_ext`), with BOOL as `rule_bool_ext`. Remaining: the other
types.theory instances and a per-rule table.

**Q7b (joint model).** Complete QLESS and NORM together, as a pair of
approximant families.

**Q8 (subtest oracle).** Pointwise extensionality is done
(`embed_le_osem_iff`). Define the dissertation's `O {s} {t}` from QLESS and
`each`, and prove its pass, fail, error and typing rules.

**Q9 (strength).** Reduce well-foundedness of computable trees to
`qlessTable`, which gives Pi-1-1 hardness. The Pi-1-1 upper bound and the
Delta-1-1 characterization wait for a formal analytical hierarchy.
