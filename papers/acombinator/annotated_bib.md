# Annotated bibliography

Extended notes on references for "Types for free". `main.tex` cites only the
salient ones. Entries marked **cited** are in the paper, and the rest are kept
here for reference.

Each entry says how far it was checked:

- **full**: the relevant text of the paper was read.
- **abstract**: the abstract or introduction was read.
- **secondary**: known only through other papers. Read it before relying on
  anything beyond the bibliographic facts.

The existing citations in `main.tex` are not repeated here unless there is more
to say about them. Detailed notes on the two main sources are in
[plotkin-1977.md](plotkin-1977.md) and [scott-1976.md](scott-1976.md).

## Closest prior work

### Goubault-Larrecq 2015 (cited, full)

J. Goubault-Larrecq, *Full abstraction for non-deterministic and probabilistic
extensions of PCF I: The angelic cases*, J. Logical and Algebraic Methods in
Programming 84(1):155-184, 2015.
[PDF](https://www.lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/jgl-jlap14.pdf)

**This is the most important omission we found.** Theorem 11.9 proves that PCF
with angelic choice is fully abstract for may-testing, with no parallel
primitive. Lemma 11.8 proves the definability behind it. Section 8 (p. 41)
defines Plotkin's parallel-or as `(M or0 N) + (N or0 M)`, which is the pattern
of our `por = \x y. x K y | y K x`.

So "may-choice makes parallel-or definable and restores full abstraction" is
known at typed PCF, and the paper must not present it as new. What differs:

| | Goubault-Larrecq 2015 | This paper |
|---|---|---|
| Language | typed PCF with choice | untyped SKJ |
| Sequencing | needs a call-by-value `let` | none |
| Model | Hoare powerdomain, values are sets | Plotkin's deterministic model |
| Comparison | whole language | `TOP`-free typed elements |
| Existential, computable elements | not treated | Theorem 19 |
| Types | given by syntax | closures, which are terms |

### Boudol 1994 (cited, abstract)

G. Boudol, *Lambda-calculi for (strict) parallel functions*, Information and
Computation 108(1):51-127, 1994.
[Abstract](http://www-sop.inria.fr/members/Gerard.Boudol/ic108.html)

An untyped precursor. It extends the lazy lambda-calculus with parallel
composition and call-by-value abstraction, over lattice domains in which
parallelism is the join. The theory is lazy, so it is not H*. Earlier report:
INRIA RR-1231, 1990. Read the full text before making a sharper comparison.

### Müller 1993/2008 (cited, full for the introduction and Section 6 statements)

F. Müller, *Full abstraction for a recursively typed lambda calculus with
parallel conditional*, arXiv:0806.1827, revision of Report 12/1993, SFB 124,
Saarbrücken.

Carries Plotkin's programme to recursive types: an approximation theorem,
adequacy, and full abstraction (Theorem 6.5) through finite definability
(Lemma 6.6). Parallelism is still a primitive case-function. It is the nearest
typed analogue of our `mu` types with a parallel operator.

## Plotkin's result and its descendants

### Sazonov 1976 (cited, secondary)

V. Yu. Sazonov, *Expressibility of functions in D. Scott's LCF language*,
Algebra i Logika 15(3):308-330, 1976. English translation: Algebra and Logic
15(3):192-206.

Goubault-Larrecq (arXiv:1903.12653) credits Plotkin and, independently, Sazonov
with showing that PCF is adequate but not fully abstract. One preprint
(Ambroszkiewicz, arXiv:1501.03043) also credits Sazonov with `por` and `exists`.
The paper claims only the first, better-sourced statement. The original is
paywalled and was not read.

Related: Sazonov, *Sequentially and parallely computable functionals*, LNCS 37,
pp. 312-318, 1975.

### Milner 1977 (cited, secondary)

R. Milner, *Fully abstract models of typed lambda-calculi*, Theoretical Computer
Science 4(1):1-22, 1977.

Formulates full abstraction and constructs the unique order-extensional fully
abstract model of PCF. The ACM Church Award citation for game semantics dates
the problem to this paper.

### Abramsky, Jagadeesan, Malacaria 2000 (cited, abstract)

*Full abstraction for PCF*, Information and Computation 163(2):409-470, 2000.
[arXiv:1311.6125](https://arxiv.org/abs/1311.6125)

### Hyland and Ong 2000 (cited, secondary)

*On full abstraction for PCF: I, II, and III*, Information and Computation
163(2):285-408, 2000.

These two papers, with Nickau 1994, give the game-semantic solution for
sequential PCF. They take the opposite route from ours: they keep PCF and change
the model, while we keep Plotkin's model and change the language.

### Loader 2001 (cited, abstract)

R. Loader, *Finitary PCF is not decidable*, Theoretical Computer Science
266(1-2):341-364, 2001.

Observational equivalence is undecidable for PCF over the booleans. This is the
limit on any explicit description of the sequential model. With a parallel
operator the finitary model is a finite poset at each type, so the contrast
favors Plotkin's model. Theorem 19's finitary fragment is `Plotkin.model_iso`.

### Longley and Normann 2015 (cited, abstract)

J. Longley and D. Normann, *Higher-Order Computability*, Springer, 2015. Chapter
7 is "PCF and Its Models".

The standard modern reference for the PCF hierarchy, including PCF+ and PCF++.

### Escardó 2004 (cited, abstract)

M. Escardó, *Synthetic topology of data types and classical spaces*, ENTCS
87:21-156, 2004. [PDF](https://martinescardo.github.io/papers/entcs87.pdf)

Treats PCF+ (parallel-or) and PCF++ (the existential). A subspace is *overt*
when it has an existential quantifier `(a -> S) -> S` into the Sierpinski type.
Our `each` is exactly this structure for the flat codes, and `SEMI` is close to
that Sierpinski type with `TOP` added. This may be a useful vocabulary for the
semiboolean part of the paper.

### Not cited

- **Stoughton 1991**, *Interdefinability of parallel operations in PCF*, TCS
  79(2):357-358. Parallel-or and the parallel conditional are interdefinable.
  This is why Plotkin's two conditionals reduce to `por`. (abstract)
- **Longley and Plotkin 1997/2000**, *Logical full abstraction and PCF*. Logical
  full abstraction is equivalent to equational full abstraction plus
  universality. They note that PCF++ has enumerators and PCF+ has no known
  analogue, which is the same role as our `each`. (full for these statements)
- **Plotkin 1999**, *Full abstraction, totality and PCF*, MSCS. Compares the
  operational and denotational notions of totality. Relevant if the paper
  addresses total programs. (abstract)
- **Escardó 2008**, *Exhaustible sets in higher-type computation*, LMCS 4(3).
  Total functionals definable with parallel extensions are already definable
  without them. (abstract)
- **Sieber 1992**, LMS Lecture Notes 177, pp. 258-269, and **O'Hearn and Riecke
  1995**, Information and Computation 120(1):107-116. Logical relations that
  cut out the non-sequential functions. (secondary)
- **Pucella and Panangaden 2001**, TCS 266(1-2):543-567. Degrees of parallelism
  at first order, with `por` at the top. (abstract)
- **Plotkin 1978**, *T^omega as a universal domain*, JCSS 17(2):209-236. A
  universal domain whose retracts give types. Worth reading beside Scott 1976
  for the closure story. (secondary)

## Nondeterminism and models of H*

- **Laird 2021**, *Extensional and intensional models for bounded and unbounded
  nondeterminism*, LMCS 17(4). Fully abstract models for may- and must-testing,
  with types as definable retracts of a universal type. (abstract)
- **Breuvart 2016**, *On the characterization of models of H\*: the semantical
  aspect*, LMCS 12(2). A K-model is fully abstract for H* iff it is hyperimmune.
  The operational companion is arXiv:1801.05150. (abstract)
- **Bucciarelli, Ehrhard, Manzonetto 2009**, *A relational model of a parallel
  and non-deterministic lambda-calculus*, LFCS. Models may-choice by union.
  (secondary)
- **Castellan, Clairambault, Winskel 2015**, *The parallel intensionally fully
  abstract games model of PCF*, LICS. (abstract)
- **Tsukada and Ong 2015**, *Nondeterminism in game semantics via sheaves*, LICS.
  (secondary)
- **Gowers 2018**, *A fully abstract game semantics for countable
  nondeterminism*, CSL. (secondary)
- **Ehrhard, Pagani, Tasson 2018**, *Full abstraction for probabilistic PCF*,
  JACM 65(4). The probabilistic analogue, relevant if SKRJ returns. (abstract)
- **Goubault-Larrecq 2019**, *Fooling the parallel or tester with probability
  8/27*, arXiv:1903.12653. Probabilistic choice alone does not define `por`,
  which shows that may-choice is doing specific work in our setting. (abstract)
- **Augustsson et al. 2023**, *The Verse calculus*, PACMPL 7(ICFP):203. A modern
  core calculus with choice laid out in the term. Check the author list before
  citing. (abstract)

## Types, contracts and parametricity

- **Ahmed, Jamner, Siek, Wadler 2017**, *Theorems for free for free:
  parametricity, with and without types*, PACMPL 1(ICFP):39. Proves parametricity
  for the polymorphic blame calculus. Its title is the nearest to ours, and it is
  the natural modern comparison for the binder. (abstract)
- **New, Jamner, Ahmed 2020**, *Graduality and parametricity: together again for
  the first time*, PACMPL 4(POPL):46. (secondary)
- **Cousot 1997**, *Types as abstract interpretations*, POPL, pp. 316-331.
  Abstract interpretation identifies abstractions with upper closure operators,
  so "types as closures" has a second lineage. We did not confirm that this paper
  itself states types as closures. (secondary)
- **Title check.** A search found no earlier paper titled exactly "Types for
  free". The nearest are Kraus 2026, *Extension types for free*, and Kellogg et
  al. 2023, *Pluggable type inference for free*.

## Synthetic data and random terms

### Bloem 2025 (cited, abstract)

P. Bloem, *Universal pre-training by iterated random computation*,
arXiv:2506.20057, 2025.

Pre-trains on randomly generated data, justified by algorithmic complexity.
It sits between Grau-Moya et al. 2024 and Cowsik et al. 2026.

### Not cited

- **Li and Teng 2026**, *Approximate Solomonoff induction: on the robustness of
  learned universal predictors*, arXiv:2610.29289. Error bounds for approximately
  optimal learned predictors. (abstract)
- **Chen and Li 2026**, *A theoretical framework for self-play theorem proving
  algorithms*, arXiv:2606.01861. A conjecturer and prover on a theorem graph.
  It concerns theorems and does not generate programs. (abstract)
- **Training language models via neural cellular automata**, arXiv:2603.10055.
  Another synthetic data source. (abstract)
- **Bendkowski, Grygiel, Zaionc**, *Asymptotic properties of combinatory logic*
  (2015), and *On the likelihood of normalization in combinatory logic* (JLC
  2017). Random SK terms normalize with positive density, at least 34%. These
  are the right starting point if we measure how often random SKJ terms cast to
  `TOP`. (secondary)
- **Bendkowski, Grygiel, Lescanne, Zaionc**, *A natural counting of lambda terms*,
  arXiv:1506.02367. Whether random lambda terms normalize depends on the size
  model, so any sampling claim must fix one. (abstract)

## Mechanization

- **de Jong**, *Domain theory in constructive and predicative univalent
  foundations* (PhD thesis). Mechanizes soundness and adequacy of the Scott model
  of PCF in Agda. (abstract)
- A search found no mechanized proof of Plotkin's full abstraction or computable
  definability, in any proof assistant. This is a weak negative, and the paper
  should not claim to be first without a dedicated search of Isabelle/HOLCF and
  the Coq domain theory libraries.

## Foundations

### Schönfinkel 1924 (cited, secondary)

M. Schönfinkel, *Über die Bausteine der mathematischen Logik*, Mathematische
Annalen 92:305-316, 1924. English translation in van Heijenoort, *From Frege to
Gödel*, pp. 355-366. The introduction names him and previously had no citation.
