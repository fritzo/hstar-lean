# Testing logic

This file states what we want to prove about propositions as `SEMI`-valued
tests, which Section `sec:inhabited` of `papers/acombinator/main.tex` presents.
The logic is from Obermeyer's dissertation (2009), Sections 3.9 and 3.10. A
text copy is at `tmp/obermeyer-2009-automated-equational-reasoning.txt`, and the
relevant parts are around lines 3440-3800. Each conjecture records its status
here, and resolved ones name their Lean theorem.

## Why

Every closure is inhabited by `TOP`, so a type cannot serve as a proposition.
Propositions are instead tests, functions into `SEMI`, whose inhabitants are
exactly `BOT`, `I` and `TOP` (`Behavior.rawSemi_cases`). The truth values are:

```text
I     pass
BOT   fail
TOP   error
```

The paper claims only what is proved here, beyond the cases of `SEMI`.

## Definitions

Here `SEMI` is `rawSemi`, the arrow is `TypeClosure.arrow`, and `I` is
`Algebra.denote .identity`.

```text
TEST         = I -> SEMI                       -- arrow I rawSemi
v : SEMI     iff  v in {BOT, I, TOP}
or  p q      = \x. p x | q x
and p q      = \x. p x (q x) | q x (p x)
guard t M    = \x. t x M
```

`p` is a *test* when `TEST p = p`. `x` passes `t` when `t x = I`, fails when
`t x = BOT`, and errors when `t x = TOP`.

## Conjectures

**TL1 (tests).** `TEST` is a closure, and `TEST p = p` iff `p x` is one of
`BOT`, `I`, `TOP` for every behavior `x`. Also `TEST f = \x. SEMI (f x)`.

**TL2 (application on semibooleans).** For `v` in `{BOT, I, TOP}` and any `y`,
`v y` is `BOT`, `y`, `TOP` respectively. For `v, w` in `{BOT, I, TOP}`,
`v w = v o w`, and `v w` is again in `{BOT, I, TOP}`.

**TL3 (connectives are tests).** If `p` and `q` are tests then `or p q` and
`and p q` are tests, with these pointwise values. Order the truth values
`BOT < I < TOP`.

```text
or:   the maximum of p x and q x.
and:  TOP if either is TOP; else I if both are I; else BOT.
```

**TL4 (laws).** On tests, prove or refute each of the following, and give a
pointwise counterexample for each refutation:

- `or` and `and` are commutative, associative and idempotent.
- `\x. BOT` is a unit for `or`, and `\x. I` is a unit for `and`.
- `\x. TOP` absorbs both connectives.
- `and` distributes over `or`, and `or` distributes over `and`.

**TL5 (no negation).** No behavior `n` satisfies `n BOT = I` and `n I = BOT`.
More strongly, no `n` sends `BOT` to `I` and `I` to `BOT`, even only on tests,
because application is monotone.

**TL6 (guards).** For a test `t`, `guard t M x` is `M` where `x` passes, `BOT`
where it fails, and `TOP` where it errors.

**TL7 (complexity, stretch).** Use the numbering of closed terms in
`PartrecCompiler` (`encodeTerm`, `ConvergesCode`, `convergence_re`,
`convergence_undecidable`, `le_identity_not_re`). For closed terms `t` and `x`
with `t` a test:

- `t x >= I` iff `t x` converges, so the pairs with `t x >= I` form an r.e. set.
- `t x <= I` iff `t x BOT` diverges, so the pairs with `t x <= I` form a co-r.e.
  set.
- Hence "x passes t" is the intersection of an r.e. and a co-r.e. set.

Prove whether "x passes t", over all closed tests `t` and terms `x`, is r.e.,
co-r.e., or neither. The dissertation claims it is complete for differences of
r.e. sets, and that is not needed here.
