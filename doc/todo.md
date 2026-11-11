# Remaining proof tasks

Please move proofs / refutations out of this file once complete.
This file should contain only remaining tasks.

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

**T3.4 (Church closure).** Prove or refute
`Hereditary.TypedOutputCover ChurchNumeral.typeCode`, and then the
corresponding premise for general hereditary codes. Preserve a shared
finite witness through the whole observation context. See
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

The checked results for P1, P2, P5, P6, and P7 and the Church
milestones are in [the paper proof audit](paper-progress.md).
The remaining statements use the paper's concrete `Behavior` semantics.

**P3 (hereditary closure).** Prove or refute
`V (Hereditary.raw τ) = Hereditary.raw τ` for every simple type code τ.
The atom and endomorphism cases are DIV and SEMI. For the Church code
use the finite reduction in `ChurchNumeral.treeOutputCover_iff_finite`.
`ChurchNumeral.ApplicativeRound.raw_eq` covers finite applicative
bodies, with one pair handling all their arity errors. The next obligation
is recursive payloads with binders and balanced spines whose arguments
may fail to forward the answer variables.

**P4 (data correctness for numerals).** Prove or refute that every
nontop fixed point of `ChurchNumeral.raw` has
`ChurchNumeral.TreeCover`. The converse is proved without a closure
hypothesis. `ChurchNumeral.church_closure_and_data_iff_outputCover`
identifies Church closure plus this remaining direction with the single
output-coverage premise above. A refutation should exhibit the extra
fixed point. The variant restricting each tree to be join-free is
refuted by `ChurchNumeral.internalJoin_counterexample`.
