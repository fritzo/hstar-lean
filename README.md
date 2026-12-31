[![Lean CI](https://github.com/fritzo/hstar-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/fritzo/hstar-lean/actions/workflows/lean.yml)
[![arXiv](https://img.shields.io/badge/arXiv-2612.31795-b31b1b.svg)](https://arxiv.org/abs/2612.31795)

# Pure untyped nondeterministic λ-calculus

Formalizing the untyped nondeterministic **λ-join-calculus** (SKJ) and
Scott's **types as closures** in Lean 4, written up in
"Types from nondeterminism" ([source](papers/acombinator/main.tex)|[arXiv](https://arxiv.org/abs/2612.31795)).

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
[a-review.md](doc/a-review.md)). Every theorem in the paper is imported by
[`Hstar/Paper.lean`](Hstar/Paper.lean) and pinned (with `#print axioms`) in
[`Test/Headlines/`](Test/Headlines/).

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

## Continuing research

Beyond the paper, checked Lean 4 results are organized into ten areas
(see [doc/landscape.md](doc/landscape.md) for a reading map,
[doc/todo.md](doc/todo.md) for open problems, and
`python3 scripts/module_index.py` for the full module index).

- **Types, finite witnesses, and lowering:** exact sampling and genericity
  of `A` ([a-genericity.md](doc/a-genericity.md),
  [finite-closures.md](doc/finite-closures.md)),
  [effective typing and deferred proofs](doc/effective-a.md), join degrees and typed
  selections ([typed-selections.md](doc/typed-selections.md)), certified
  lowering ([a-lowering.md](doc/a-lowering.md)), and no universal retraction
  onto idempotents ([no-universal-retraction.md](doc/no-universal-retraction.md)).
- **Affine data and shared execution:** affine (`BCKI`) representatives of
  total Scott data ([data-as-affine-terms.md](doc/data-as-affine-terms.md))
  and eager affine reduction on a shared-heap machine
  ([eager-affine.md](doc/eager-affine.md)).
- **Quotation, oracles, and semantic induction:** boxed-semiset quotation and
  the stratified comparison oracle `QLESS`
  ([semiset-codes.md](doc/semiset-codes.md),
  [quoting-oracle.md](doc/quoting-oracle.md)), implicit observability
  ([implicit-observability.md](doc/implicit-observability.md)), and covariant
  semantic induction and structural games
  ([semantic-induction.md](doc/semantic-induction.md),
  [structural-game.md](doc/structural-game.md)).
- **[Reflection and induction](doc/reflection-roadmap.md)** translate proofs
  of [full second-order arithmetic](doc/source-arithmetic.md) into
  [eleven Horn clauses on one unary predicate](doc/eleven-clauses.md)
  over the [program algebra](doc/background-laws.md).
  [Two variables per added clause](doc/two-variables.md) suffice.
  The [local join](doc/local-joins.md) and [annihilator](doc/annihilators.md)
  presentations use order and vanishing tests respectively for membership.
  The [working rule sets](doc/working-theory.md) include direct substitution,
  [signed bridges](doc/working-logic.md) and [checked replays](doc/working-replays.md).
  See the [research goals](doc/ethos.md) for how proof translation and
  theorem discovery fit together.
- **[Dependent types and Lean folds](doc/dependent-research.md)** connect
  [three-valued tests](doc/guarded-substitution.md) to Scott closures on
  observations. A [dependent proof translation](doc/dependent-transfer.md)
  gives [executable extraction](doc/church-extraction.md) at finite
  constructor signatures. [Natural Lean operations](doc/lean-folds.md)
  compile to composition. Two such programs generate
  [binary words and languages](doc/binary-languages.md).
- **[Quoting Lean](doc/kernel-quotation.md)** preserves kernel syntax.
  [Context tests](doc/kernel-context.md) characterize safe erasure under
  binders. For a [finite kernel table](doc/kernel-matrix.md), a signed
  comparison of ordinary programs recovers every answer. The
  [uniform checker](doc/quoted-search.md) remains conditional.
- **[Set theory and induction](doc/program-foundations.md)** use sets
  that act on arguments. The [original translation](doc/zfc-transfer.md)
  adds a closed assertion that a
  [finite class theory](doc/class-models.md) has a well-founded model.
  Every proof of Zermelo–Fraenkel set theory with choice in the source
  calculus gives a program deduction. [Indexed callback tables](doc/callback-sets.md)
  give a smaller assertion with internal Foundation. Adding
  [membership stages](doc/stage-induction.md) yields a native
  fixed-point equation. [Callable sets](doc/callable-sets.md) combine
  the proof transfer with [elimination of 34 native shortcuts](doc/conservative-stages.md)
  and support [nested universes](doc/set-universes.md). For [learning new rules](doc/conservative-learning.md),
  distinguish the conservativity of translated assertions from that of
  [native program laws](doc/native-validity.md). A counterexample to a
  native law amounts to [one equation](doc/equation-witnesses.md).
- **[Unique fixed points](doc/unique-fixed-points.md)** characterize
  well-founded recursion on presented datatypes. For
  [hereditarily finite sets](doc/program-sets.md), the tree quotient
  and iterated power sets yield the same callback enumerator.
- **Extensional E-graphs and proof complexity:** persistent atlases and
  two-layer distillation ([extensional-atlas.md](doc/extensional-atlas.md)),
  Horn saturation storage bounds
  ([axiom-compression.md](doc/axiom-compression.md)), and proof complexity
  ([proof-complexity.md](doc/proof-complexity.md)).
- **Diffusion, criticality, and stochastic search:** quadratic evolution and
  criticality ([quadratic-diffusion.md](doc/quadratic-diffusion.md),
  [criticality-learning.md](doc/criticality-learning.md)), fiber entropy
  ([fiber-entropy-conjectures.md](doc/fiber-entropy-conjectures.md)),
  reversible Markov quotients ([markov-quotients.md](doc/markov-quotients.md)),
  and angelic search ([angelic-search.md](doc/angelic-search.md)).
- **Probabilistic inference:** calculus-independent bounds for missing mass,
  support discovery, Rational Speech Acts, and Sequential Monte Carlo
  ([doc/inference/README.md](doc/inference/README.md)).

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
