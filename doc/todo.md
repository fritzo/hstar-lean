# Remaining proof tasks

Please move proofs / refutations out of this file once complete.
This file should contain only remaining tasks.

## The generic pair for ABIND

Proposal: [a-reduction.md](a-reduction.md). Conjectures, with statements,
dependencies and suggested proofs, are in
[a-reduction-conjectures.md](a-reduction-conjectures.md). Pomagma's
`type_constructor_design.md` cites the same IDs. Target G5: the bound pair of
`ABIND r s. M` reduces as one generic admissible pair, in which s is an atom
and r is its greatest left inverse. Work in this order:

1. **E1.** Prototype generic-pair head reduction and search for
   counterexamples to G4, especially bodies that forge the section or
   measure its arity. Bounded search failure proves nothing.
2. **Checked-by-hand target.** Prove `ABIND r s. ⟨r TOP, s BOT⟩ = ⟨TOP, TOP⟩`
   using box pairs. It needs no extended syntax and is a short Lean warm-up.
3. **G0.1–G0.4.** Extended syntax, head reduction, context lemma,
   precongruence, and the characterisation of r as the greatest left
   inverse of s.
4. **G5** as a conditional theorem, with G3 and G4 as named hypotheses.
5. **G2** (discharge), then **G3** (dominance).
6. **G4** (approximation). This is the main obstacle: generalise the marker
   construction of `Hereditary.closure_raw`.
7. **G1** (conservativity) and **G7** (reducer laws), for Pomagma.

G6 (the Horn-clause route) and G8 (small families) are an alternative and a
side track; see the conjectures file.

## Operational semantics of A in Pomagma

The proved and refuted tasks, exact theorem names, counterexamples, and review
commands are in [the operational task audit](operational-task-audit.md).
`ABIND r s. M` means `A (λr s. M)`, and `Tσ` is the raw polynomial cast with
erasure `Eσ`.

**T1.3 (generic repaired candidate).** Give an explicit finite syntactic
repair on head normal forms, including arbitrary nonnormal payload
programs, with

```text
Tσ x = candσ x ⊔ SEMI (Eσ x) BOT.
```

**T3.4 (general typed output coverage).** Prove or refute
`Hereditary.TypedOutputCover τ` for general hereditary codes. The Church
instance is proved by `ChurchNumeral.typedOutputCover`, and raw closure
for every code is proved independently by `Hereditary.closure_raw`.
Preserve a shared finite typed witness through the whole observation
context. See
[hereditary-casts.md](hereditary-casts.md).

**T4.1 (mixed composition).** Decide when an arrow code composed with a
polynomial code is a closure, and when μ codes compose to closures.
Seek a structural criterion for the general codes, using the fixed-point
preservation obligation recorded in the task audit, or give counterexamples.

**T4.2 (typing soundness).** Specify a cast-inserting term translation for
System F through V, and prove
`Γ ⊢ a : A ⇒ ⟦A⟧ ⟦a⟧ = ⟦a⟧`, including its environment and substitution
contracts.

**T4.3 (no universal retraction).** Prove or refute nonexistence of a
behavior p satisfying all three conditions:

```text
p p = p
∀ x, p x ∘ p x = p x
∀ x, x ∘ x = x → p x = x.
```

The target is this concrete contextual quotient; a nonexistence result in
a different domain model requires an explicit transfer theorem.

## Search soundness premises

Premises of the lambda-join search design in
`../pomagma-private/doc/nn_sat_design.md` that are not yet proved. Its
lifts, relaxations, probe bounds, witness substitution, and nogood
subsumption need only context monotonicity and beta. Its conjunction claims
are `exists_splits_iff`, `exists_splitsMany_iff`, and
`killed_iff_le_killableUpper` (see [conjunction-splitting.md](conjunction-splitting.md)).
The variable, scoped-occurrence, and annotated pruning contracts are checked;
their exact scope and theorem names are in
[the search soundness audit](search-soundness.md). Each remaining semantic
premise below is for concrete `Behavior`; a theorem about a Lean model of
AffineStore syntax is a correspondence argument for the C++ reducer, not
a proof about it.

**S2.2 (Pomagma annotation correspondence).** Emit or infer binding,
observer, and scoped-occurrence certificates for Pomagma's actual program
encoding, and establish their erasure/path correspondence with reducer
terms. The actual ten-argument peer-check shape and arbitrary nested
continuation choices now have checked local certificates; see
[the audit](search-soundness.md). Mapping a whole Python-generated or
C++-stored Sudoku program to those certificates, or validating the reverted
inference experiment, is not established.

**S3 (refutation by closed head regions).** The search graph refutes a set
of explored non-HNF nodes whose head steps lead back into the set, where a
head JOIN leads to all of its parts. It also refutes a node when every part
of its head JOIN is refuted, and treats removal of BOT parts and duplicate
parts as equations. For SKJ code this is close to the definition:
`Converges` is a finite `Succeeds` derivation that chooses one JOIN part at
each `j_left`/`j_right` step. The missing statement is for lambda-join
terms: define nondeterministic head reduction on closed lambda-join `Expr`
and prove that a term converges, after compilation, iff some finite head
path reaches a head normal form. Region soundness and backward propagation
then follow by induction on that path.

**S4 (structural characterization beyond chains).** The incomparable
TOP/BOT pair and the identity-payload counterexample are proved, together
with the exact observation criterion `not_universallyAdditive_iff`; see
[the search soundness audit](search-soundness.md). Characterize the pairs
on which every behavior is additive by a structural condition on
conjunctions of distinguishing observations across copies. Establish a
necessary and sufficient condition relating these mixed-choice tests to
uniform killability, beyond the proved convergence-test characterization.
The proposed common-shape criterion is proved for Church pairs as
`pair_universallyAdditive_iff`: the two pairs are universally additive
exactly when their join equals the pair of joined fields. Extend the
characterization beyond behaviors with a common Church-pair shape.

## Paper: Definable Data Types as Lattices

All seven tasks are resolved in the concrete `Behavior` semantics.
P3 is `Hereditary.closure_raw`, and P4 is
`ChurchNumeral.raw_fixed_iff_top_or_finite_joins`, with joins permitted
inside Church trees. Exact statements, proofs, the narrower join-free
refutation, and verification commands are in
[the paper proof audit](paper-progress.md).
