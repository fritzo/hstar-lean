# Notes on Plotkin (1977), *LCF Considered as a Programming Language*

G. D. Plotkin. Theoretical Computer Science 5(3):223-255, 1977.
PDF: <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>
(33 scanned pages; journal page p is PDF page p - 222).

These notes paraphrase the paper and give theorem and page numbers for
citation. They were made by reading the whole scan on 2026-11-23. Nothing here
is checked in Lean.

Notation: `BOT` is Plotkin's bottom, `TOP` is his added element `T` of
Example 3.5, `>` is his conditional, `:>` is his parallel conditional, `EXISTS`
is his existential constant, and `d => e` is his step function.

## Overview

- The paper relates the operational and denotational semantics of PCF in three
  steps: adequacy (§3), full abstraction after adding parallelism (§4), and
  definability of all computable elements after adding one more constant (§5).
- The mismatch has one stated cause: the domains contain parallel functions,
  while reduction is deterministic (p. 224, p. 236).
- The added parallelism is limited. It does not allow parallel computations to
  produce inconsistent (different) results (p. 224).
- Plotkin takes the method from Wadsworth. Thm 3.1 and Thm 4.3 are the PCF
  analogues of Wadsworth's results for head normal forms in the
  lambda-beta-eta calculus (p. 224-225).

## §2 PCF (p. 225-230)

- Types: ground `iota` and `o`, and arrows. Programs are closed terms of ground
  type.
- Standard constants `L_0`: `tt`, `ff`, `>_iota`, `>_o`, and `Y_sigma`.
  Arithmetic `L_A` adds numerals `k_n`, `+1`, `-1`, and the zero test `Z`.
- Evaluation is a partial function from programs to constants, given by a
  deterministic call-by-name reduction (p. 226-227).
- The standard model uses continuous functions over the flat domains
  `T = {BOT, tt, ff}` and `N` (p. 228-229).
- Complete lattices could replace cpos at some cost in artificiality. Example
  3.5 shows what goes wrong when they are used in the natural way (p. 228).

## §3 Termination (p. 230-233)

- **Thm 3.1 (adequacy):** `Eval_A(M) = c` iff `A[M](BOT) = A[c]`. The proof uses
  computability predicates by induction on types, with syntactic approximants
  `Y^(n)` for recursion (Lemmas 3.2, 3.3).
- Adequacy does not determine the model:
  - **Example 3.4 (`A_1`):** adds an element `infinity` to `D_iota`.
  - **Example 3.5 (`A_2`):** uses `T+ = {BOT, tt, ff, TOP}` and `N+` with a top
    element, where the conditional on `TOP` returns `TOP`.

## §4 Equivalence and full abstraction (p. 233-248)

- Operational preorder: `M <=_L N` iff for every program context, if `C[M]`
  evaluates to `c` then so does `C[N]`. A semantics is *fully abstract* when
  its order coincides with this preorder (p. 233-234).
- **Thm 4.1:** for a suitable model, adequacy is equivalent to denotational
  order implying operational order, and to the same statement for equality.
- **The counterexample (p. 234-236).** For `a : (o, o, o)`, `M_i` returns `k_i`
  if `a tt BOT` and `a BOT tt` are true and `a ff ff` is false, and otherwise
  diverges. `M_0` and `M_1` are operationally equivalent because no PCF term
  passes all three tests, yet the models separate them.
- **Table 1 is parallel-or**, written `V`, and separates them in `A_A` and `A_1`:

  ```text
  V    | BOT  ff   tt
  -----+-------------
  BOT  | BOT  BOT  tt
  ff   | BOT  ff   tt
  tt   | tt   tt   tt
  ```

- **Table 2** is the extension `V+` that separates them in `A_2`:

  ```text
  V+   | BOT  ff   tt   TOP
  -----+------------------
  BOT  | BOT  BOT  tt   tt
  ff   | BOT  ff   tt   TOP
  tt   | tt   tt   tt   tt
  TOP  | tt   TOP  tt   TOP
  ```

- **Lemma 4.2 (activity):** a terminating program either ignores a given
  subterm or eventually calls it first. This is the determinism that rules out
  `V`.
- One alternative is a smaller domain of deterministic functions. Vuillemin's
  sequential functions work at first-order types but not higher. Plotkin leaves
  this open (p. 236).
- **The parallel extension (p. 236-237).** `L_PA` adds two parallel conditionals
  `:>_sigma : (o, sigma, sigma, sigma)`, for ground `sigma`:

  ```text
  :> p x y = x    if p = tt
           = y    if p = ff
           = x    if p = BOT and x = y
           = BOT  if p = BOT and x != y
  ```

  Reduction is non-deterministic but Church-Rosser. The ordinary conditional is
  simulated by `:>`, and **parallel-or is defined as `V = \p q. :> p tt q`**
  (p. 237; named parallel or on p. 252).
- **Thm 4.3 (full abstraction):** for `L_PA` terms, `M <=_{A_PA} N` iff
  `M <=_PA N`, and likewise for equality.
- **Lemma 4.4 (Scott):** `T`, `N` and their function spaces are consistently
  complete algebraic cpos. Finite elements are lubs of finite sets of step
  functions `d => e`.
- **Lemma 4.5 (finite definability):** every finite element of each `D_sigma` is
  `L_PA`-definable. The induction on types simultaneously defines `e`,
  `e => tt`, and when it exists `(e => tt) | (f => ff)`. This is the key step of
  Thm 4.3 (p. 239-240).
- **`A_1` and `A_2` remain not fully abstract for `L_PA` (p. 240-241).**
  - For `A_1`, a recursive identity on integers differs from `\x. x` at
    `infinity`.
  - For `A_2`, adding `TOP` gives `tt | ff` a value, so the function
    `h = ((tt => tt) => tt) | ((ff => ff) => ff)` exists. In `A_PA` it does
    not, because `tt => tt` and `ff => ff` have a common upper bound while `tt`
    and `ff` do not. With `N_0 = \p. > p tt BOT` and `N_1 = \p. > p BOT ff`,
    `h` separates `M_0 = \a. > (a N_0) (> (a N_1) BOT tt) BOT` from
    `M_1 = \a. > (a N_0) (> (a N_1) BOT ff) BOT`, which are equivalent in
    `L_PA`.
- **Thm 4.6:** every fully abstract general interpretation receives a
  monomorphism from `A_PA`, which is a weak initial object. Fully abstract
  interpretations with that property are isomorphic to `A_PA`.
- **Thm 4.7:** a pointwise-ordered fully abstract interpretation with the
  standard `Y_iota` and suitable elements `T` and `F` is isomorphic to `A_PA`.
  Plotkin conjectures that some fully abstract interpretation has a nonstandard
  `Y_iota` (p. 248).

## §5 Computability (p. 248-254)

- An element is *computable* iff the set of finite elements below it is r.e.
  (p. 249). Every `L_PA`-definable element is computable, but not conversely.
- **The existential (p. 250):** `EXISTS : ((iota, o), o)` is

  ```text
  EXISTS f = ff   if f(BOT) = ff
           = tt   if f(n) = tt for some n >= 0
           = BOT  otherwise
  ```

  It is computable and not `L_PA`-definable. Plotkin calls it the best continuous
  approximation to the existential quantifier.
- **Thm 5.1 (definability):** an element of `D_sigma` is computable iff it is
  definable from `L_PA+EXISTS`. The proof uses apartness tests `#^sigma`
  (Lemma 5.2).
- `EXISTS` is needed only for elements of level at least 2, and only recursion
  operators of level 3 are used (p. 253).
- No further parallel constants of this kind are needed: `L_PA+EXISTS` is the
  maximal language of computable functions, up to interdefinability (p. 253).
- `L_PA+EXISTS` has a Church-Rosser operational semantics, and the analogues of
  Thm 3.1, 4.3, 4.6 and 4.7 hold (p. 254).
- Stated next steps: other discrete domains, and a good definition of "concrete
  datatype" (p. 254).

## Relevance to the A-combinator paper

- Our `\x y. x K y | y K x` has exactly the values of Table 1 on BOT, K, F.
- `:>` and `J` differ on disagreement. `:>` returns BOT when the branches differ
  and the test is BOT, so its parallelism stays consistent. `J` returns their
  join, as in `K | F`.
- **Example 3.5 and the `A_2` argument are a direct warning for our definability
  target.** Adding TOP to the booleans gives `tt | ff` a value and so creates
  elements such as `h` that have no counterpart in Plotkin's flat model. Lemma
  4.5 cannot be assumed to carry over to types containing TOP.
- Plotkin needs two additions, `:>` and `EXISTS`. `J` with `Y` does the work of
  both: `PlotkinFlat.definable_iff_re` proves that closed SKJ terms realize exactly
  his computable elements, over a flat domain of codes in place of his naturals.
  The `ff` clause of `EXISTS` is one extra join branch.
- Lemma 4.5 is the proof template for finite definability over flat booleans.
