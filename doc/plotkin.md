# Plotkin's full abstraction in SKJ

This file states what we want to prove about SKJ and Plotkin's PCF model
(G. D. Plotkin, *LCF considered as a programming language*, TCS 1977). Reading
notes are in [plotkin-1977.md](../papers/acombinator/plotkin-1977.md). Open
items are also listed in [todo.md](todo.md). Each conjecture records its status
here, and resolved ones name their Lean theorem.

## Why the statement needs care

SKJ modulo H* is fully abstract by construction, so "SKJ is fully abstract"
says nothing. The meaningful claim compares typed SKJ programs with Plotkin's
standard model `D`.

The comparison cannot use the BOOL closure directly. BOOL contains TOP, and
Plotkin's Example 3.5 shows that adding TOP to the booleans creates elements
with no counterpart in his model. `BoolTables.table_sequential` shows that
inhabitants of `BOOL -> BOOL -> BOOL` stay sequential at TOP. We therefore
compare through a logical relation whose ground values exclude TOP.

## Definitions

Simple types are `sigma ::= o | iota | sigma -> sigma`.

`D o` is the flat domain `{BOT, tt, ff}`, `D iota` is the flat domain of closed
SKJ terms, the datatype `mu t. 1 + 1 + 1 + t * t`, and `D (a -> b)` is the continuous functions from `D a` to `D b`, ordered
pointwise.

Plotkin's `iota` is the flat naturals. Any countably infinite flat domain plays
the same role, and SKJ's own syntax needs no numbering. Ground values are realized
by `BOT`, `tt = K`, `ff = F = K I`, and Scott-encoded terms: `S = \s k j a. s`,
`K = \s k j a. k`, `J = \s k j a. j`, `x y = \s k j a. a x y`.

`d` is *realized* by a closed SKJ behavior `x`, written `R sigma d x`, when:

```text
R o d x          iff  x is the code of d
R iota d x       iff  x is the code of d
R (a -> b) f x   iff  for all d, u, R a d u implies R b (f d) (x u)
```

The logical order on behaviors is:

```text
Rel ground x y    iff  x, y are codes of ground values d <= e
Rel (a -> b) f g  iff  for all elements u, v of a,
                      Rel a u v implies Rel b (f u) (g v)
```

The *elements* of `sigma` are the behaviors `x` with `Rel sigma x x`. The
arrow clause quantifies over elements because a non-monotone `f` can otherwise
sit below a monotone `g`.

## Conjectures

**PL1 (finite definability over booleans). Proved:
`Plotkin.finite_definability`.** For every type built from `o`,
every element of `D sigma` is realized by a closed SKJ term. This is the
analogue of Plotkin's Lemma 4.5, with `J` in place of his parallel conditional.

Proof plan: define realizers `t d` and tests `c d` together by induction on
types, where `c d x` is `I` if `x` realizes something above `d` and `BOT` if it
realizes something else. A function is the finite join of its step functions,
and the step `a => b` is realized by `\x. c a x (t b)`. Joins of consistent
elements are realized by `J`.

**PL2 (full abstraction over booleans). Proved: `Plotkin.model_iso` and
`Plotkin.full_abstraction`.** For types built from `o`, the elements
of `sigma` modulo `Rel` are isomorphic to `D sigma` as posets, and for elements
`x, y`:

```text
Rel sigma x y  iff  for all elements c of sigma -> o, c x <= c y
```

**PL3 (J gives Plotkin's EXISTS). Proved: `PlotkinFlat.exists_realizes`.** The closed term

```text
EXISTS = \g. each (\c. g c K BOT) | g BOT BOT F
```

realizes Plotkin's `EXISTS : (iota -> o) -> o`. It returns `ff` if `f BOT = ff`,
`tt` if `f c = tt` for some code `c`, and `BOT` otherwise.

**PL4 (finite definability with codes). Proved:
`PlotkinFlat.finite_definability`.** For all types over `o` and `iota`, every
finite element of `D sigma` is realized by a closed SKJ term. Here `D` uses
continuous function spaces, and `FiniteEl` is the closure of ground values under
step functions and pointwise consistent joins.
`PlotkinFlat.finiteEl_iff_compact` proves that this closure is exactly the compact
elements of `D` (Plotkin's Lemma 4.4), so every compact element is definable.

**PL5a (contextual order with codes). Proved:
`PlotkinFlat.full_abstraction`.** For elements `x, y` of any type over `o` and
`iota`, `Rel sigma x y` iff `c x <= c y` for all elements `c` of `sigma -> o`.
This says the logical order is the typed contextual order. It does not by itself
mention `D`.

**PL5b (identification with `D`). Proved: `PlotkinFlat.model_embedding`.** At
every type over `o` and `iota`, each element of `sigma` realizes a unique element
of `D sigma`. If `x, y` realize `d, e`, then `Rel sigma x y` iff `d <= e`. So
elements modulo `Rel` embed in `D sigma` as a poset, and the image contains every
compact element. The image is countable, so it is a proper subset of `D sigma`
at types such as `iota -> o`. PL6 asks whether it is exactly the computable
elements.

The proof needs a recursive retract. Pomagma's lazy types contain partial data,
while `iota` is flat, so we use

```text
flatCode = Y \r c. c S K J (\x y. strictApp (r x) (r y))
```

`flatCode` fixes BOT and every code, and its `k`th unfolding truncates codes at
depth `k`. Lifted through arrows, the unfoldings realize finite projections of
`D`. A convergent observation of `flatCode` uses a finite unfolding, which shows
that every typed program acts continuously.

**PL6 (computable elements). Proved: `PlotkinFlat.definable_iff_computable`.**
An element `d` of `D sigma` has a closed SKJ realizer iff SKJ semidecides the codes
of the finite elements below `d`. This is the analogue of Plotkin's Theorem 5.1,
with `J` and `Y` alone in place of his `:>` and `EXISTS`.

- **Codes.** A finite element is a closed term read as a tree, with `K p q` for
  the step `p => q` and `J f g` for a join (`Coded`).
- **Decoding.** One closed program per type decodes a code into a realizer, and
  another into a test (`decode_spec`).
- **Validity.** Every `D sigma` is coherent (`compat_plub`), so two steps are
  consistent iff their arguments conflict or their outputs agree. This gives a
  total boolean program deciding whether a tree denotes an element (`cons_iff`,
  `valid_iff`, `validP_spec`).
- **Computable implies definable.** With `w` the semidecider and `R` the decoder,
  `each (\c. w c (R c))` realizes `d`, where

  ```text
  each f = f S | f K | f J | each (\x. each (\y. f (x y)))
  ```

- **Definable implies computable.** A realizer `x` gives the semidecider
  `\c. valid c (test c x) BOT` (`semidecides_below`). The validity guard keeps
  invalid codes away from the tests.

**PL6a (compiler). Proved: `PartrecCompiler.compile_spec`.** Each
`c : Nat.Partrec.Code` compiles to a program on Scott numerals that computes
`c.eval` and is `BOT` where it is undefined.

**PL6b (undecidability, ST2). Proved:
`PartrecCompiler.convergence_undecidable`, `le_identity_not_re`,
`admissible_not_re`.** Under a concrete numbering of closed terms, convergence is
undecidable, and neither `t <= I` nor the admissible pairs are r.e.

**PL6c (SKJ semidecides exactly the r.e. sets). Proved:
`PlotkinFlat.semidecidable_iff_re`, using `PartrecCompiler.convergence_re`.** A
head-reduction machine on numbered configurations shows that convergence of closed
terms is r.e. With the compiler, a set of codes is semidecided in SKJ iff it is r.e.
in Mathlib's sense.

**PL6, standard form. Proved: `PlotkinFlat.definable_iff_re`.** An element of
Plotkin's model has a closed SKJ realizer iff the codes of the finite elements
below it form an r.e. set. So the image of `model_embedding` is exactly his
computable elements.
