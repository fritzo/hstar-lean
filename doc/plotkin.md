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

`D o` is the flat domain `{BOT, tt, ff}`, `D iota` is the flat natural numbers,
and `D (a -> b)` is the continuous functions from `D a` to `D b`, ordered
pointwise.

Ground values are realized by `BOT`, `tt = K`, `ff = F = K I`, and Scott
numerals `0 = \z s. z`, `n+1 = \z s. s n`.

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

**PL3 (J gives Plotkin's EXISTS). Proved: `Plotkin.exists_realizes`.** The closed term

```text
EXISTS = \g. (Y \r n. g n K BOT | r (n+1)) 0 | g BOT BOT F
```

realizes Plotkin's `EXISTS : (iota -> o) -> o`. It returns `ff` if `f BOT = ff`,
`tt` if `f n = tt` for some `n`, and `BOT` otherwise.

**PL4 (finite definability with numbers). Proved:
`PlotkinNat.finite_definability`.** For all types over `o` and `iota`, every
finite element of `D sigma` is realized by a closed SKJ term. Here `D` uses
continuous function spaces, and `FiniteEl` is the closure of ground values under
step functions and pointwise consistent joins. We have not proved that this
closure contains every compact element of `D`, which is Plotkin's Lemma 4.4.

**PL5a (contextual order with numbers). Proved:
`PlotkinNat.full_abstraction`.** For elements `x, y` of any type over `o` and
`iota`, `Rel sigma x y` iff `c x <= c y` for all elements `c` of `sigma -> o`.
This says the logical order is the typed contextual order. It does not by itself
mention `D`.

**PL5b (identification with `D`).** If `d, e` in `D sigma` are realized by `x, y`,
then `Rel sigma x y` iff `d <= e`, and every element of `sigma` realizes a unique
element of `D sigma`. The boolean proof picks a realizer for every argument, which
fails here because `D iota -> o` has uncountably many elements. The route is
Plotkin's Lemma 4.4: every element is the directed join of finite elements.

**PL6 (computable elements).** Every computable element of `D sigma`, in
Plotkin's sense that the finite elements below it form an r.e. set, is realized
by a closed SKJ term. This is the analogue of his Theorem 5.1, with `J` and `Y`
alone in place of his `:>` and `EXISTS`. It needs a compiler from a standard
model of computation to SKJ, which also resolves ST2.
