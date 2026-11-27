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

**N4 (open unit law).** Prove or refute the open contextual comparison

```text
Less (n := 1) (.var 0) (s_a (r_a (.var 0)))       -- I ⊑ν s ∘ r
```

The next obligation is a first-use decomposition of a successful run
with the marker interpreted as identity. Locate an inspecting operand
with a nonempty marker stack, and replay the enclosing continuation
after removing that one marked call. Preserve the source observation
with strictly fewer forced marked calls and retain the shared assignment
through the enclosing inspected operand. If the law fails, give the
separating context. See the [marked-call lemmas](generic-abind-audit.md#scoped-readback-of-a-marked-call).

An equivalent target, `contextual_open_unit_iff_finite_observers`, asks
for a new admissible pair for every finite Böhm observer that succeeds
on `r, s, I`. The observer must succeed on `r', s', s' ∘ r'`, with both
fields and the composition using the same new pair.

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

**AS5 (independence of the fixed-point clauses).** `Behavior.aSpecFix_iff`
shows that `ASpec` is equivalent to Comp, Nat and the hypothesis-free
clause `F a ⊑ a`, where `A = Y F`. Prove each of these three clauses
independent, as `ALeastnessExamples` does for `ASpec`. The bottom
behavior fails only the fixed-point clause. Check whether `⟨DIV, TOP⟩` and
`A ⊔ P'` satisfy the fixed-point clause.

**AS6 (Pomagma derives soundness of its definition).** The soundness half
`Afp ⊑ A` uses only the pair projections, the head rule, strictness, and
fixed-point induction. Check that Pomagma's `a.theory` rules derive it,
for example from the widening law and the `⟨I, I⟩` instance of the
admissible-pair rule. Completeness, `A ⊑ Afp`, is not expected to follow
from the rules.

**AS7 (self-marked chain).** Prove or refute that the `self` candidate
of [a-simple.md](a-simple.md#simpler-candidates-as7) denotes A:

```text
A = Y λa. ⟨I, I⟩ | a (λr s. ⟨λu. r (u TOP) K | r (u (s BOT)) (K r), λx y. s ⟨x, y⟩⟩)
```

Each widened pair checks its new field with its own section as marker,
so A would be the join of one chain of pairs defined without A.
Soundness is immediate. Completeness needs a replay in which each
field's marker has a fixed width, not a fresh one. It agrees with the
generic machine on 6,944 sampled cases, including 1,200 with nested
binders.

## Generic pair reducer obligations from Pomagma

**N7 (recursive scoped matching readback).** A finite join of inspected
responses is insufficient in general, even with no ambient head or local
pair openings. An exact recursive readback would need to retain the
unbounded alternatives and their scopes. See
[open inspection](a-reduction-conjectures.md#inspection-of-open-operands-n7).

## Types and polymorphism

**T3.4 (multi-atom prenex closure and typed output coverage).** Prove
closure and typed output coverage for prenex casts with multiple atoms.
For each finite Böhm source, seek one admissible assignment that attains
the cast and whose retractions reject the other atoms' sections. For
coverage, obtain one finite typed witness for the whole observation
context. See [prenex binding](hereditary-casts.md#prenex-binding).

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

**Q0 (notation cleanup).** Replace the Unicode top symbol in `Quoting.lean`
and `QLess.lean` with the `TOP` local notation.

**Q1 (extensional codes).** Define `QT x = quote (termOf x)` and prove
`EVAL_QT`, injectivity, flatness, properness, non-monotonicity, `CODE_QT`,
`CODE_QT_pair` and `eqC_QT`, plus the TOP strictness laws of EVAL, QUOTE
and QAPP.

**Q2 (QLESS on extensional codes).** Restate reflection, the bound by `I`,
definability of answers, and the BOT, TOP and pair laws for `QLESS (QT a)
(QT m)`.

**Q3 (SEMI-typed answers).** Wrap each atom in `rawSemi` and prove that
SEMI fixes `QLESS x y` for all `x` and `y`.

**Q4 (CODE as a closure).** Prove or refute `CODE_idem`. If needed, use
`closure CODE`, then prove `QLESS x y = QLESS (CODE x) (CODE y)`.

**Q5 (SKJO model and rule mirror).** Interpret LESS, NLESS, EQUAL, FIXES,
CLOSED and QT on `OTerm`s over the completed oracle. Prove one named
theorem per proposed quoting and oracle rule.

**Q6 (transfer of the existing theories).** Prove that the order, sk,
join, closures, types and a rules hold over SKJO classes, family by family.
The open question is compactness of TOP in the completion, which the
extensionality rules reflecting TOP need. Prove it or give a directed
family below TOP whose supremum is TOP.

**Q7 (NORM).** Generalize completed constants to an indexed family. Define
NORM by finite lookup tables, and prove `QAPP_H {f} {x} = {f x}` and
`QUOTE_H {x} = {{x}}` on extensional codes.

**Q8 (subtest oracle).** Prove pointwise extensionality of the completed
order. Then define the dissertation's `O {s} {t}` from QLESS and `each`, and
prove its pass, fail, error and typing rules.

**Q9 (strength).** Reduce well-foundedness of computable trees to
`qlessTable`, which gives Pi-1-1 hardness. The Pi-1-1 upper bound and the
Delta-1-1 characterization wait for a formal analytical hierarchy.
