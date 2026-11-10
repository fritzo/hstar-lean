# Notes on Scott (1976), *Data Types as Lattices*

Dana Scott. SIAM J. Comput. 5(3):522–587, 1976. Also Oxford PRG-5.
Local scan: `~/Dropbox/papers/lambda-calculus/scott-1976-datatypes-as-lattices.pdf`
(68 PDF pages; journal page p is PDF page p − 519, e.g. p. 549 = PDF 30).
Dedicated to the memory of Christopher Strachey.

These notes paraphrase the paper and give equation, theorem, and page
numbers for citation. They were made by reading the whole scan on
2026-11-10. Nothing here is checked in Lean.

## Overview and stance

- Everything is modeled inside one "universal" domain Pω, the subsets of ω
  ordered by inclusion. Elements are *multiple-valued* integers: ⊥ = ∅ is
  "undefined", ⊤ = ω is "overdefined" (p. 528–529).
- The goal is *conceptual organization*, not representation or efficiency
  (p. 539–540). The tone is terse: definitions, numbered equations, short
  theorems, then informal discussion; proofs are deferred to Appendix A.
- The closing hope (p. 524): develop a proof theory for this language along
  the lines of Milner's LCF.

## §1 Continuous functions (p. 524–527)

- Positive (Scott) topology; basis {x | e_n ⊆ x} for finite e_n.
- Thm 1.1 characterization of continuity; Thm 1.2 graph theorem
  (`fun`/`graph`); Thm 1.3 substitution; Thm 1.4 least fixed point
  `fix(f) = ⋃ fⁿ(∅)`.
- Thm 1.5 extension theorem; Thm 1.6 embedding theorem: every countably
  based T₀ space embeds in Pω.

## §2 Computability and definability (p. 527–534)

- Language LAMBDA (Table 2, p. 529): 0, x+1, x−1, conditional z ⊃ x, y,
  application, abstraction. All values are multiple-valued.
- (2.7) the conditional on z ∈ {⊥, 0, positive, both} gives ⊥, x, y, x ∪ y.
- Thm 2.1 continuity; Thm 2.2 (α), (β), (ξ) valid; (η) fails in Pω
  (Table 1, p. 523). Thm 2.4 combinators 0, suc, pred, cond, K, S.
- (2.8) Y; Thm 2.5 first recursion theorem: Y(u) = fix(f).
- (2.9)–(2.13) application distributes over unions in the function
  position (not in the argument).
- **(2.15) x ∪ y = (λz.0) ⊃ x, y**: LAMBDA can define binary union.
  (2.16) ⊤ = Y(λx. 0 ∪ (x+1)).
- **(2.18) a = λx.a iff a = ⊥ or a = ⊤**: ⊥ and ⊤ are the only fixed
  points of K. (Cited in our paper next to Div = V K.)
- (2.19)–(2.25) tuples ⟨x₀,…⟩ and the sequence combinator `$`.
- Thm 2.6 definability: computable = r.e. graph = LAMBDA-definable.
- p. 534 a long aside doubting that the equivalence of λ-definability with
  r.e. is good evidence for Church's thesis.

## §3 Enumeration and degrees (p. 535–539)

- Single generator G (3.3); Thm 3.1 generator theorem; `val` enumerates
  RE (Thm 3.2); second recursion theorem (3.3); incompleteness (3.4);
  Myhill–Shepherdson completeness (3.5); enumeration degrees are the
  finitely generated combinatory subalgebras (3.6); semigroup theorem (3.7).
- Equality of values `val(n) = val(m)` is Π⁰₂-complete (p. 537), the same
  complexity as our observational equality.

## §4 Retracts and data types (p. 539–549)

- A **retract** is a with a = a ∘ a (p. 540); its range equals its fixed
  points. Notation u : a means u = a(u); λu:a.τ abbreviates λu.τ[a(u)/u].
- Examples (4.1)–(4.3): `fun = λu λx. u(x)`, `pair`,
  **`bool = λu. u ⊐ 0, 1`** using the *doubly strict* conditional (4.4),
  which returns ⊤ when z is both zero and positive. Range of bool is
  {⊥, 0, 1, ⊤} (p. 541).
- Thm 4.1 lattice theorem: fixed points of a continuous function form a
  complete lattice, those of a retract a continuous lattice. **Every
  separable continuous lattice is a retract of Pω** (p. 541, via Thm 1.6).
- p. 541: is the lattice of retracts continuous? Ershov proved not
  (Appendix A).
- Order on retracts: a ◁ b iff a = a∘b = b∘a (Thm 4.2). Strictness: a(⊥) = ⊥.
  Any retract can be made strict, at the cost of continuity in a (p. 542).
- (4.6) `open`; (4.7) `int` with int(u) = ⊥, u, or ⊤ for u = ∅, a single
  integer, or several integers.
- Type operators (4.8)–(4.10):
  - **a ↝ b = λu. b ∘ u ∘ a** (function space; our arrow s → t);
  - a ⊗ b = λu. ⟨a(u₀), b(u₁)⟩;
  - a ⊕ b = λu. u₀ ⊐ ⟨0, a(u₁)⟩, ⟨1, b(u₁)⟩.
  (4.11) (a ↝ b) ∘ (a′ ↝ b′) = (a′ ∘ a) ↝ (b ∘ b′), contravariant on the left.
- Thm 4.3 function space; Thm 4.4 product (with fst, snd, diag, eval,
  curry): **retracts form a cartesian closed category** (p. 544).
- **Thm 4.5 sum: u : a ⊕ b iff u = ⊥, u = ⊤, u = ⟨0,u₁⟩ with u₁ : a, or
  u = ⟨1,u₁⟩ with u₁ : b.** This is exactly the shape of our disambiguated
  Sum. ⊕ is not the categorical coproduct (p. 545).
- (4.38) `tree = nil ⊕ (tree ⊗ tree)` via Y; Thm 4.6 limit theorem
  (Y(F) is a retract if F maps retracts to retracts, with an inverse-limit
  description when F is monotone and strictness-preserving).
- (4.39) `lamb = int ⊕ (lamb ↝ lamb)` and a semantics ℋ for LAMBDA
  itself (4.40)–(4.45); `exp` as abstract syntax.

## §5 Closure operations and algebraic lattices (p. 549–553)

- **Closure operation: I ⊆ a = a ∘ a** (p. 549). Projections are retracts
  with a ⊆ I, "opposite" to closures. fun, open, int are closures.
  (5.1) u ⊆ λx. u(x), i.e. (5.2) I ⊆ I ↝ I.
- **(5.3) boool = λu. u ⊇ 0, ⊤+1**: the closure modification of bool,
  since bool is not a closure. Its closed sets are **⊥, 0, ⊤+1, ⊤** (four
  values; "both" is ⊤). This matches our deterministic Bool, not our
  five-element Boool.
- (5.5)–(5.10) a different pairing [x, y] (evens and odds) is needed for
  closures, because the usual pairing gives projections.
- Thm 5.1, 5.2: fixed points of a closure form an algebraic lattice, and
  every countably based algebraic lattice is the range of a closure.
- Thm 5.3 function space for closures; (5.12)–(5.13) closure products and
  sums; Thm 5.4.
- **(5.14) V = λa λx. Y(λy. x ∪ a(y))**; (5.15) V(a)(x) is the least y ⊇ x
  with a(y) ⊆ y.
- **Thm 5.5 universe theorem: V is a closure operation and its fixed points
  are exactly the closure operations.** The proof is (5.16)–(5.21). Scott
  credits the "universe" idea and essentially the construction of V to
  Per Martin-Löf and Peter Hancock (p. 551, and Appendix B p. 577).
- (5.22)–(5.24) ⊠, ⊞, ↝ as maps V ↝ (V ↝ V).
- **Thm 5.6 limit theorem: if f : V ↝ V then Y(f) : V**, i.e. the least
  fixed point of a map on closures is a closure. V(⊥) = I.
- (5.25) d = Y(λa. I ∪ (a ↝ a)) is a nontrivial closure isomorphic to its
  own function space, a quick route to a model satisfying (η) (p. 553).

## §6 Subsets and their classification (p. 553–559)

- Using functions such as `mid` and `perf` to carve out "total" or
  "perfect" elements, e.g. finite trees.
- Descriptive classes of subsets of Pω, each with a typical set (Table 3,
  p. 558): open {x | 0 ∈ x}, closed {⊥}, G_δ {⊤}, ..., B_δ {u | u₀ = u₁},
  Σ¹₁, Π¹₁. Thm 6.1–6.7 characterize each as {x | f(x) = ...}.
- (6.4) `top` removes ⊤ to give "topless" trees; Scott argues semilattices
  can be derived from lattices by such top-cutting (p. 558).

## §7 Total functions and functionality (p. 559–565)

- Restricted equivalence relations on Pω (symmetric, transitive), i.e.
  partial equivalence relations; E_a for a retract a.
- (7.6)–(7.8) A → B, A × B, A + B; Thm 7.1 closure theorem: they form a
  cartesian closed category *with* coproducts. Thm 7.2 relates E to
  retracts: E is a full CCC embedding.
- (7.9) N = total integers. N → N is B_δ; ((N→N)→N) is Π¹₁; each arrow
  adds a quantifier.
- Thm 7.3: I, K, S are characterized by their functionality over all
  relations.
- **Thm 7.4 iterator theorem (Plotkin): the Church iterators Zₙ are exactly
  the elements with functionality (A → A) → (A → A) for all A.** This is
  data correctness for Church numerals via PERs, relevant to our
  hereditary-cast conjecture.
- Open questions (p. 565): which λ-terms have functionality; can
  λx. x(x) be typed.

## Appendices (p. 566–587)

- App. A: proofs. p. 573–575: Ershov's proof that the space RET of retracts
  is not a continuous lattice (meet is not continuous), using nonextensive
  retracts built from a dense linear order; also found by Hosono and Sato.
- App. B: history. LAMBDA and the retract calculus are Scott's; the
  graph model was anticipated by Plotkin (1972) and implicit in
  Myhill–Shepherdson and Friedberg–Rogers. Section 5's V is due to
  Martin-Löf and Hancock; the limit theorem is Scott's; Thm 7.4 is Plotkin's.

## Relevance to the A-combinator paper

- Our closures, V, arrow, and recursive types follow §§4–5 directly.
- Scott's finite types depend on multiple-valued LAMBDA (2.15) and the
  doubly strict conditional (4.4). This is the same reason the calculus with
  join escapes the range property.
- Scott's ⊕ (Thm 4.5) and boool (5.3) have the shape of our disambiguated
  Sum and Bool. Our polynomial "doubled-vowel" types (Boool etc.) keep
  joins of distinct constructors below ⊤, which Scott's types do not.
- Scott's types are built from integer tags and conditionals; ours come
  uniformly from one combinator A applied to a signature's generator.
- Scott has no analogue of A or of a supremum over retraction pairs.
- §7 PERs and Plotkin's iterator theorem are the natural target for data
  correctness of hereditary casts.
