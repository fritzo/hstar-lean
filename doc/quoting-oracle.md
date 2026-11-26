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
definable: `oracle F` is a join of equality tests on codes, and
`oracle_quote` gives its exact answers. An oracle program means

```
sem R m = sup over finite F <= R of embed (m (oracle F))
```

in the completed observation order of `Hstar/ObservationCompletion.lean`.
The table step `R |-> {(a, m) | embed a <= sem R m}` is monotone because
`a` is oracle-free. `qlessTable` is its least fixed point (Mathlib's
`OrderHom.lfp`).

Results:

- `mem_qlessTable`: the fixed-point equation.
- `QLESS_eq`: `QLESS {a} {m} = [LESS a m]`.
- `QLESS_const`, `eq_iff_qless`: on oracle-free right sides `K b`, QLESS
  decides the H* order, and two questions decide H* equality.
- `QLESS_congr`: QLESS respects H* equality of both arguments. This holds
  even though each finite oracle tests syntax.
- `QLESS_query`: a right side may ask QLESS its own question, covariantly.
- `unstratifiedStep_ne`, `not_monotone_unstratifiedStep`: if the left
  argument may also call the oracle, no table is a fixed point. The witness
  is the diagonal program `d = \o. o {d} {BOT}`, built from the recursion
  theorem.

## Scope and open obligations

1. `sem` substitutes finite oracles before evaluation, so it does not need
   application on the completion. A context lemma relating `sem` to an
   application on the completion is still open. Without it, no theorem
   says that `sem` is a precongruence on oracle programs.
2. Ill-typed arguments fail (`BOT`) instead of erroring (`TOP`).
3. Extensional codes, meaning codes modulo a free admissible theory T with
   quote congruence for E-graph and AffineStore equalities, still lack a
   model. `QLESS_congr` is the first piece: the oracle's answers already
   respect H* on both arguments.
4. Neither the Pi-1-1 upper bound nor Delta-1-1 hardness of `qlessTable` is
   stated. Mathlib lacks the hyperarithmetical hierarchy.
