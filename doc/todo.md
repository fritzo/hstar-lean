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

Open statements behind the framed review notes in
`papers/acombinator/main.tex`. Each would strengthen the paper; none is
assumed by a checked theorem. Notation is that of the paper: `Tσ = A gσ` is
the raw polynomial cast, `⊑` is observational order on `Behavior`, and a
*pure* term is one built from S, K, and application only.

**P1 (range property for H\*).** Prove or refute: for every closed pure
term F, the set `{ ⟦F M⟧ | M closed pure }` of behaviors is a singleton or
infinite. Barendregt §20.2 proves this modulo β-conversion (and for r.e.
theories); Polonsky (J. Symb. Logic 77(4), 2012) shows it fails for H, so
the H\* case needs its own argument, presumably by continuity on Böhm
trees. Also decide the variant where M ranges over all closed SKJ terms.
The failure with join is already checked: `div_fixed_iff` gives a range of
exactly two points. Until P1 is settled, the paper's Remark 1 cites the
β-conversion theorem only.

**P2 (elements of polynomial types, uniformly).** For every signature σ:

```text
(a) Tσ x = x  ⇒  x = ⊤, or every successful finite observation of x
    persists on a finite join of constructor terms below x.
(b) If σ = (0,…,0) with m constructors, the fixed points of Tσ are exactly
    ⊥, ⊤, and the joins of nonempty sets of constructors (2^m + 1 values).
(c) There is a finite disambiguator dσ, uniform in σ, such that the fixed
    points of P Tσ dσ are exactly ⊤ and the single constructor terms
    (with ⊥ as well when σ has more than one constructor).
```

(a) should be a restatement of the existing rounding lemma; (b) is
Conjecture 7 of the paper, checked for m = 0, 1, 2 as DIV, SEMI, BOOOL;
(c) generalizes the named BOOL, BOX, MAYBE, SUM, PROD theorems. Together
they turn the polynomial theorem from a closure theorem into a data-type
theorem.

**P3 (hereditary closure).** This is T3.4 above, stated in the paper as
Conjecture 10: `V (Hereditary.raw τ) = Hereditary.raw τ` for every simple
type code τ, via `TypedOutputCover τ`. The Church code is the first case.

**P4 (data correctness for numerals).** Assuming P3 for the Church code,
characterize the fixed points of `ChurchNumeral.raw`: prove or refute that
they are exactly ⊤ and the behaviors every finite observation of which
persists on a finite join of partial Church trees below them. This is the
analogue of Plotkin's iterator theorem (Scott 1976, Thm. 7.4), with joins
and limits admitted. A refutation should exhibit the extra inhabitant.

**P5 (small checked examples used in the exposition).**

```text
SEMI f = ⊥ if f = ⊥;  I if ⊥ ≠ f ⊑ I;  ⊤ otherwise     (one named theorem)
f ⊥ ≠ ⊥  ⇒  DIV ∘ f ∘ ⊥ = ⊤, with (DIV, ⊥) admissible
not := (BOOL → BOOL) (λb. b F K):
  not K = F,  not F = K,  not J = ⊤,  not ∘ not = BOOL
not' := (BOOOL → BOOOL) (λb. b F K):  not' J = J
```

Also give each binder law (4.2)–(4.8) of the paper its own named
declaration in the appendix table.

**P6 (claims stated from the literature).** Either check or cut:
dependent products by type passing with V as the type of types (Berardi,
Berline); and name in the paper the checked theorem by which typed payload
closures commute with the polynomial cast and yield the recursive numeral
type.

**P7 (statistics).** Report the size of `Term.aConstructor` in S/K/J
nodes and the number of files and lines on which `Behavior.a_tfae`
depends.
