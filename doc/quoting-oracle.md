# Quoting and the oracle QLESS

This note records the checked part of the plan to add the dissertation's
codes (section 5.2) and the oracle O (section 5.5) to H*. The names follow
the uniform Q-lifting `QF {x1} ... {xn} = {F x1 ... xn}`:

| name    | type                    | law                    |
|---------|-------------------------|------------------------|
| `EVAL`  | `code -> any`           | `EVAL {x} = x`         |
| `QAPP`  | `code -> code -> code`  | `QAPP {f} {x} = {f x}` |
| `QUOTE` | `code -> code`          | `QUOTE {x} = {{x}}`    |
| `QLESS` | `skj -> code -> SEMI`   | `QLESS {a} {m} = [LESS a m]` |

`QLESS` is the one relation in the table, so it returns a SEMI verdict
(`I` pass, `BOT` fail) rather than a code. `[LESS a m]` is that verdict.
`doc/testing-logic.md` supplies the logic of these verdicts.

## Free codes: `Hstar/Quoting.lean`

Codes are the Scott encodings `quote x` of `Hstar/FlatCode.lean`. `EVAL`,
`QAPP` and `QUOTE` are SKJ behaviors.

- `EVAL_quote`, `QAPP_quote`, `QUOTE_quote`: the computation equations.
- `EVAL_QUOTE`, `EVAL_QAPP`, `QUOTE_QAPP`: their consequences on codes.
- `denote_fixTerm`: Kleene's second recursion theorem. Every behavior `g`
  has a term `d` with `d = g {d}`.
- `not_exists_quote_behavior`: no behavior computes `{x}` from `x`.
  `I I` and `I` behave alike but have distinct codes.
- `QAPP_EVAL_QUOTE_ne`: the co-Kleisli law `QAPP {EVAL} (QUOTE c) = c`
  fails on every free code.

So the comonad holds on free codes only up to a quotient. Extensional codes
need codes modulo an admissible theory T. That quotient is not an SKJ
behavior, and its model is still open (see below).

## The oracle: `Hstar/QLess.lean`

The left argument of `QLESS` is a pure SKJ term `a`. The right argument is
an oracle program, represented by an SKJ term `m` that abstracts the oracle
and is read as `m QLESS`. Both arguments are therefore free codes, and no
four-atom code type is needed.

A table `R` is a set of pairs `(a, m)`. Its finite subtables `F` are
definable: `oracle F` is a join of equality tests on codes, guarded by the
flat check `CODE`, and `oracle_quote` gives its exact answers.

## Completed constants: `Hstar/CompletedConstants.lean`

An `OTerm` is built from behaviors, one constant `oracle`, and application.
Given a directed family `X` of definable approximants, a term means

```
osem X t = sup over i of embed (t with oracle := X i)
```

in the completed observation order of `Hstar/ObservationCompletion.lean`.

- `embed_app_le_iSup`: application preserves directed suprema in its
  argument. This is `context_profile_cover` from
  `Hstar/ObservationContinuity.lean`, lifted to the completion.
- `osem_app_le`, `osem_fill_le`: the semantics is a precongruence.
- `osem_le_iff_contextual`: the context lemma. The completed order equals
  the contextual preorder over all `OTerm` contexts, where a term converges
  when one of its instances converges.

## The oracle: `Hstar/QLess.lean`

The approximants `oracle F`, for finite `F <= R`, form a directed family.
So `meaning R t` is the completed semantics of SKJO terms, and
`le_iff_contextual` is its context lemma. A program `m` means
`sem R m = meaning R (m oracle)`. `OTerm.abs` compiles an SKJO term `t` to a
program with `sem_abs : sem R t.abs = meaning R t`.

The table step `R |-> {(a, m) | embed a <= sem R m}` is monotone because
`a` is oracle-free. `qlessTable` is its least fixed point (Mathlib's
`OrderHom.lfp`). `QLESS x y` is the meaning of the SKJO term `oracle x y`
over this table, for arbitrary behaviors `x` and `y`.

Results:

- `mem_qlessTable`: the fixed-point equation.
- `QLESS_eq`: `QLESS {a} {m} = [LESS a m]`.
- `QLESS_const`, `eq_iff_qless`: on oracle-free right sides `K b`, QLESS
  decides the H* order, and two questions decide H* equality.
- `QLESS_congr`: QLESS respects H* equality of both arguments. This holds
  even though each finite oracle tests syntax.
- `mem_qlessTable_fill`: QLESS is monotone in the meaning of its right
  argument under every SKJO context.
- `QLESS_query`: a right side may ask QLESS its own question, covariantly.
- Partial and ill-formed arguments behave as in arithmetic on partial
  numerals. `QLESS_bot_left` and `QLESS_bot_right` give `BOT`.
  `QLESS_error_left`, `QLESS_error_right`, `QLESS_top_left` and
  `QLESS_pair_left` give `TOP` whenever `CODE` raises the argument to TOP,
  for example `TOP` or `{a} | {b}` with `a != b`.
- `unstratifiedStep_ne`, `not_monotone_unstratifiedStep`: if the left
  argument may also call the oracle, no table is a fixed point. The witness
  is the diagonal program `d = \o. o {d} {BOT}`, built from the recursion
  theorem.

## Scope and open obligations

1. The completed semantics interprets terms over the oracle through their
   approximants. Application of two arbitrary completed elements is still
   not defined on the completion.
2. `CODE` is extensive (`le_CODE`), and fixes codes and BOT. It is not
   proved idempotent, so it is not yet shown to be a closure.
3. Extensional codes, meaning codes modulo a free admissible theory T with
   quote congruence for E-graph and AffineStore equalities, still lack a
   model. `QLESS_congr` is the first piece: the oracle's answers already
   respect H* on both arguments.
4. The dissertation's subtest oracle O is not yet derived from QLESS.
5. Neither the Pi-1-1 upper bound nor Delta-1-1 hardness of `qlessTable` is
   stated. Mathlib lacks the hyperarithmetical hierarchy.
