[![Lean CI](https://github.com/fritzo/hstar-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/fritzo/hstar-lean/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24988107.svg)](https://doi.org/10.5281/zenodo.24988107)

# Pure untyped nondeterministic λ-calculus

Formalizing the untyped nondeterministic **λ-join-calculus** (SKJ) and
Scott's **types as closures** in Lean 4, written up in
[Types from nondeterminism](papers/acombinator/main.tex).

[What survives a change of description?](doc/landscape.md) connects types,
observation, program search, and inference through a few small examples.

## Main result

In the contextual observation model of pure SKJ (`S`, `K`, `J`, and
application), a single finite closed combinator **`A`** defines polynomial,
hereditary, and System F types as closures (`I ⊑ t = t ∘ t`, inhabitants
`t x = x`)—with no type system in the language:

```text
A = ⨆ { ⟨r, s⟩ | r ∘ s ⊑ I },       ⟨r, s⟩ = λf. f r s
```

Three characterizations of `A` are proved equivalent with zero `sorry` and
only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Characterization | Statement | Lean entry point |
| --- | --- | --- |
| Order-theoretic | `Completion.A` is the supremum of all admissible pairs `r ∘ s ⊑ I` in the completed observation order (including completed pairs). | `Completion.aConstructor_eq_A`, `aConstructor_eq_sSup_completedPairs` |
| Algebraic | Three universal Horn clauses uniquely determine `A` (each proved independent). | `Behavior.a_tfae`, `eq_aConstructor_of_aSpec` |
| Constructive | One short recursive SKJ term realizes the exact supremum: `A = Y λa. ⟨I,I⟩ ⊔ a (λr s. ⟨λu. r (u TOP) K ⊔ a (λr' s'. r (u (s' BOT)) (K r')), λx y. s ⟨x,y⟩⟩)`. | `ASimpleIdentity.term_eq_A`, `Completion.a_definable` |

See [papers/acombinator/main.tex](papers/acombinator/main.tex) and the
companion docs ([a-characterizations.md](doc/a-characterizations.md),
[a-simple.md](doc/a-simple.md), [a-leastness.md](doc/a-leastness.md),
[a-review.md](doc/a-review.md)).

## Paper results and Lean entry points

Every theorem in the paper is imported by [`Hstar/Paper.lean`](Hstar/Paper.lean)
and pinned (with `#print axioms`) in [`Test/Headlines/`](Test/Headlines/).

| Result | Lean declaration | Module |
| --- | --- | --- |
| Concrete H\* observation quotient & Böhm approximation | `Observation.Behavior`, `Bohm.cover` | [`Solvability.lean`](Hstar/Solvability.lean), [`Bohm/Cover.lean`](Hstar/Bohm/Cover.lean) |
| Corrected universal closure `V` and intersection `P` | `closure_least`, `intersection_fixed_iff` | [`DefinableClosure.lean`](Hstar/DefinableClosure.lean), [`TypeIntersection.lean`](Hstar/TypeIntersection.lean) |
| Three characterizations of `A` & head rule | `Behavior.a_tfae`, `aConstructor_head_le_iff` | [`A/Definable.lean`](Hstar/A/Definable.lean), [`A/Leastness.lean`](Hstar/A/Leastness.lean) |
| Every finite Church polynomial `A`-cast is a join-preserving closure | `Polynomial.raw_closure`, `raw_preservesJoin` | [`Polynomial/Types.lean`](Hstar/Polynomial/Types.lean), [`Polynomial/Inhabitants.lean`](Hstar/Polynomial/Inhabitants.lean) |
| Exact (disambiguated) polynomial types & concrete type rules | `Polynomial.exact_fixed_iff`, `BasicTypes` | [`Archive/PolynomialDisambiguation.lean`](Hstar/Archive/PolynomialDisambiguation.lean), [`BasicTypes.lean`](Hstar/BasicTypes.lean) |
| Hereditary & prenex arrow casts, Church numerals, payload `any` | `Hereditary.codeRaw_isClosure_all`, `ChurchNumeral.raw_fixed_iff_treeCover` | [`Hereditary/CodeUniversal.lean`](Hstar/Hereditary/CodeUniversal.lean), [`Church/TreeRepair.lean`](Hstar/Church/TreeRepair.lean) |
| Cast-inserting System F compilation (soundness, β/η) | `SystemF.HasType.sound`, `SystemF.Ty.isClosure_denote` | [`SystemF.lean`](Hstar/SystemF.lean), [`SystemF/Substitution.lean`](Hstar/SystemF/Substitution.lean) |
| Operational `ABIND` machine, adequacy & Galois insertion | `GenericABind.closed_adequacy`, `contextual_retraction_adjunction_open` | [`GenericABind/ConcreteAdequacy.lean`](Hstar/GenericABind/ConcreteAdequacy.lean), [`GenericABind/OpenUnit.lean`](Hstar/GenericABind/OpenUnit.lean) |
| Plotkin flat model embedding, full abstraction & RE definability | `PlotkinFlat.full_abstraction`, `definable_iff_re` | [`Plotkin/Flat.lean`](Hstar/Plotkin/Flat.lean), [`Archive/PlotkinRE.lean`](Hstar/Archive/PlotkinRE.lean) |
| Sequentiality, parallel-or classification & `SEMI` testing logic | `BoolTables.or_classification`, `TestingLogic.isClosure_testType` | [`BoolTables.lean`](Hstar/BoolTables.lean), [`TestingLogic.lean`](Hstar/TestingLogic.lean) |

[No universal retraction](doc/no-universal-retraction.md) proves that no
program maps every input to an idempotent while fixing all idempotents.
On the completed observation lattice a monotone selector exists, but
every such selector fails to preserve the same increasing limit.

[Principal partitions and small witnesses for joins](doc/principal-partitions.md)
shows how to split a prenex cast into binary checks, infer which atoms
must coincide at a fixed arrow shape, and bound the number of alternatives
needed to witness a failed Boolean cast comparison.

[Join degrees and finite witnesses](doc/join-degrees.md) gives composition
rules for bounds on the number of alternatives needed by an observation.
After a raw polynomial cast, every callback on A admits a finite selection
of admissible pairs exactly when all constructors are nullary.

[Genericity of A](doc/a-genericity.md) explains when nonlinear consumers
commute with A and when two binders can share one exact pair.

[Finite closures](doc/finite-closures.md) give exact maximum instances of A
and bounded SKJ implementations of intersection, including higher-order bounds.
[An infinite descending chain](doc/finite-closures.md#scott-naturals-above-the-infinite-successor-spine)
and [an infinite antichain](doc/finite-closures.md#a-finite-program-for-the-infinite-antichain)
both admit exact sampling after casting by finite programs.

[Lowering A](doc/a-lowering.md) gives direct elimination rules, finite
stopping certificates and limits on computable depth and width bounds.

[Lowering intersection](doc/intersection-lowering.md) compiles certified
higher-order intersections to SKJ using binary iteration.

[One exact pair for a finite batch](doc/sampling-a.md) shows how to
sample A at increasing widths. For any finite batch of finite-range
casts, one shared exact pair eventually reproduces all the results.
[ATrial.program](Hstar/A/Trial.lean) implements bounded trials as a
closed SKJ term with width and depth arguments.

[Typed selections](doc/typed-selections.md) computes bounds for explicit
argument casts, proves optimal selection sizes for first-order shapes,
and shows why Scott naturals admit two-input comparisons while a single
typed list test has unbounded join degree. [Test degrees](doc/test-degrees.md)
separates the costs of passing and raising an error.

[Data as affine terms](doc/data-as-affine-terms.md) asks who supplies the
recursion when data is executable. Every finite Scott numeral has an affine
representative. Among Church numerals, only zero and one do. The
[Lean proofs](Hstar/AffineData.lean) also show why Boolean Scott lists
admit an affine sorter at each fixed length but no single affine sorter
for all lengths.

Additional work in progress—including extensional quoting and the stratified
reflection oracle `QLESS` ([quoting-oracle.md](doc/quoting-oracle.md)),
search pruning soundness ([search-soundness.md](doc/search-soundness.md)),
and open tasks ([todo.md](doc/todo.md))—can be indexed locally with
`python3 scripts/module_index.py`.

The [stochastic angelic search theory](doc/angelic-search.md) connects
head rollouts to contextual solvability and gives quantitative bounds for
decision guidance, universal restarts, and shared rejection memoization.
[Active inference](doc/active-agent.md) connects cached rollouts to noisy
pooled questions, Bayesian updates and posterior sampling on finite supports.

The [probabilistic inference library](doc/inference/README.md) studies
shared empirical supports, finite elimination and sequential inference
independently of the term calculus. For recursive listeners it separates
fixed-depth results on countable spaces from uniform bounds on finite spaces.

## Calculus and semantic scope

```text
S f g x = f x (g x)       K x y = x       J x y = x ⊔ y
I = S K K                 r ∘ s = λx. r (s x)
(f ⊔ g) x = f x ⊔ g x    f x ⊔ f y ⊑ f (x ⊔ y)
```

Application associates left; join is associative, commutative, and
idempotent; equality is contextual H\* observational equality. The concrete
quotient embeds in the complete lattice of unions of solvability profiles
([completed-observations.md](doc/completed-observations.md)). Raw polynomial
casts (`DIV`, `SEMI`, `BOOOL`, `BOOX`, `MAAYBE`, `SUUM`, `PROOD`) preserve
choices and are already closures; their disambiguated counterparts (`UNIT`,
`BOOL`, `BOX`, `MAYBE`, `SUM`, `PROD`, `NUM`) merge corresponding payloads
([basic-types.md](doc/basic-types.md), [tuple-types.md](doc/tuple-types.md)).

## Build and verify

Install [Elan](https://github.com/leanprover/elan). To build and kernel-replay
just the paper's theorems:

```sh
lake exe cache get
lake build Hstar.Paper
lake env leanchecker --fresh Hstar.Paper
```

To run the full test suite (all targets, pinned statements and `#print axioms`
in [`Test/Headlines/`](Test/Headlines/), Mathlib syntax and
environment linters in [`Test/Lint.lean`](Test/Lint.lean), and `lake shake`
import minimization):

```sh
lake test
```

To build the paper PDF and a self-contained arXiv source tarball (`papers/acombinator/build/arxiv.tar.gz`):

```sh
make -C papers/acombinator
make -C papers/acombinator arxiv
```

## References

- **Dana S. Scott (1976)**, *Data Types as Lattices*, SIAM J. Comput. 5(3)
  (markdown summary: [scott-1976.md](papers/acombinator/scott-1976.md)).
- **Gordon D. Plotkin (1977)**, *LCF Considered as a Programming Language*, Theor. Comput. Sci. 5(3).
  (markdown summary: [plotkin-1977.md](papers/acombinator/plotkin-1977.md)).
- **Henk P. Barendregt (1984)**, *The Lambda Calculus: Its Syntax and Semantics*.
- **Fritz H. Obermeyer (2009)**,
  [*Automated Equational Reasoning in Nondeterministic λ-Calculi Modulo Theories H\**](https://fritzo.org/thesis.pdf)
  (plain-text companion: [obermeyer-2009-automated-equational-reasoning.txt](doc/references/obermeyer-2009-automated-equational-reasoning.txt)).
- **[Pomagma](https://github.com/fritzo/pomagma)**: a Horn-rule based
  forward-chaining theorem prover and E-graph inference engine for H\*.

## License

[Apache License 2.0](LICENSE).
