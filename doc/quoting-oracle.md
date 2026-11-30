# Quoting and the oracle QLESS

This note records the checked part of the plan to add the dissertation's
codes (section 5.2) and the oracle O (section 5.5) to H*. The names follow
the uniform Q-lifting `QF {x1} ... {xn} = {F x1 ... xn}`:

| name    | type                    | law                    |
|---------|-------------------------|------------------------|
| `EVAL`  | `code -> any`           | `EVAL {x} = x`         |
| `QAPP`  | `code -> code -> code`  | `QAPP {f} {x} = {f x}` |
| `QUOTE` | `code -> code`          | `QUOTE {x} = {{x}}`    |
| `QLESS` | `skj -> code -> SEMI`   | `QLESS {a} {m} = [LESS a (m QLESS)]` |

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

The comonad therefore holds on free codes only up to a quotient. `CODE x =
x | clash x` is the flat check on codes: `CODE_quote`, `CODE_bot`,
`CODE_top`, `CODE_pair` and `le_CODE`. Extensional codes are task Q1 below.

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

The left argument of `QLESS` is a pure SKJ term `a`. The right argument is
an oracle program, an SKJ term `m` that abstracts the oracle and is read as
`m QLESS`, so both arguments are free codes. A table `R` is a set of pairs
`(a, m)`. Its finite subtables `F` are definable: `oracle F` is a join of
equality tests on codes guarded by `CODE`, and `oracle_quote` gives its
exact answers. The approximants `oracle F`, for finite `F <= R`, form a directed family.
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


## Remaining proofs

These tasks prepare the rule sets proposed in
[oracle_design.md](../../pomagma-private/doc/oracle_design.md) in
pomagma-private. They are tracked as Q0 to Q9 in [todo.md](todo.md).
Dependencies:

```
Q1 -> Q2 -> Q5        Q3, Q4 -> Q5        Q7 -> Q5 (NORM rules)
Q5 -> Q6              Q8 and Q9 need only the current QLess.lean
```

Status: Q0 to Q4 are done. Q5 is done for the oracle.theory rules
(`Hstar/Pomagma/Oracle.lean`). In Q6, the compactness question is settled
negatively and the reflection and fixed-point families are transferred
(`Hstar/OracleTransfer.lean`). Q7 is done with NORM as its own completed
constant (`Hstar/Archive/Norm.lean`). In Q8, pointwise extensionality is done
(`embed_le_osem_iff`). The definition of O in Q8, a joint QLESS and NORM
model, the per-rule table of Q6, and Q9 remain open. The intended model codes H* classes, not terms: `{x}` is the Scott code
of a fixed representative of the class of `x`. That covers every E-graph and
AffineStore equation, so codes modulo a smaller admissible theory T are no
longer needed by pomagma.

### Q0. Notation cleanup

**Done.** Both files use the `TOP` local notation.

`Quoting.lean` and `QLess.lean` write the top element with the Unicode down
tack (U+22A4), which AGENTS.md forbids. Replace it with the project
convention `local notation "TOP" => (Top.top : Behavior)`. Do the same for
the completion, writing `(Top.top : Completion)` where needed. The new
modules below use `TOP` from the start.

### Q1. Extensional codes

**Done** in `Hstar/ExtensionalCodes.lean`, with every target below, plus
`quote_le_quote_iff` and `termOf_injective`.

New module `Hstar/ExtensionalCodes.lean`, importing `Quoting`:

```lean
def QT (x : Behavior) : Behavior := quote (termOf x)

theorem EVAL_QT (x : Behavior) : app EVAL (QT x) = x
theorem QT_injective : Function.Injective QT
theorem QT_le_QT_iff (x y : Behavior) : QT x ≤ QT y ↔ x = y
theorem not_QT_le_bot (x : Behavior) : ¬ QT x ≤ ⊥
theorem not_top_le_QT (x : Behavior) : ¬ TOP ≤ QT x
theorem not_monotone_QT : ¬ Monotone QT
theorem CODE_QT (x : Behavior) : app CODE (QT x) = QT x
theorem CODE_QT_pair {x y : Behavior} (h : x ≠ y) : app CODE (QT x ⊔ QT y) = TOP
theorem eqC_QT (x y : Behavior) :
    app (app eqC (QT x)) (QT y) = open Classical in if x = y then idB else ⊥
```

These need the following lemmas:
- `EVAL_quote` and `denote_termOf`.
- Injectivity of `termOf`, which follows from `denote_termOf`.
- Flatness, from `termCode.val_le_iff` at `Part.some`.
- For `not_top_le_QT`, apply `eqC (QT x)`. Then `eq_top` and `eq_quote`
  give `TOP <= I`, which contradicts `Verdict.identity_ne_top`.
- `not_monotone_QT` compares `QT BOT` with `QT TOP`.
- `CODE_QT_pair` is `CODE_pair` composed with injectivity.

Q1 also adds the TOP strictness laws of free codes:

```lean
theorem EVAL_top : app EVAL TOP = TOP
theorem QUOTE_top : app QUOTE TOP = TOP
theorem QAPP_top_left (b : Behavior) : app (app QAPP TOP) b = TOP
```

They follow from `caseOf_top`.

### Q2. QLESS on extensional codes

**Done** in `QLess.lean`, with every target below.

These go in `QLess.lean`, with `prog m = .app (.const m) .oracle`:

```lean
theorem QLESS_QT (a m : Behavior) :
    QLESS (QT a) (QT m) =
      verdict (Completion.embed a ≤ meaning qlessTable (prog m))
theorem QLESS_QT_le (a m : Behavior) : QLESS (QT a) (QT m) ≤ Completion.embed idB
theorem QLESS_QT_closed (a m : Behavior) : ∃ b, QLESS (QT a) (QT m) = Completion.embed b
theorem QLESS_QT_bot_right (a : Behavior) : QLESS (QT a) ⊥ = ⊥
theorem QLESS_QT_error_right (a : Behavior) {y : Behavior} (hy : app CODE y = TOP) :
    QLESS (QT a) y = Completion.embed TOP
theorem QLESS_QT_pair_left {a b : Behavior} (h : a ≠ b) (y : Behavior) :
    QLESS (QT a ⊔ QT b) y = Completion.embed TOP
```

- Instantiate `QLESS_eq` and the existing BOT and TOP lemmas at `termOf a`
  and `termOf m`.
- Rewrite `sem` with `denote_termOf`.
- The pair law also uses `QT_injective`.

### Q3. SEMI-typed answers

**Done.** `atom p = \x y. SEMI (preAtom p x y)`, and `QLESS_semi` holds.

Wrap each atom's output in `rawSemi`, the SEMI closure from
`BasicTypes.lean`. The target is

```lean
theorem QLESS_semi (x y : Behavior) :
    meaning qlessTable (.app (.const rawSemi) (ask x y)) = QLESS x y
```

so that `FIXES SEMI APP APP QLESS x y` holds for all arguments.
- `atom_quote` survives, because `rawSemi_fixed_iff` fixes `I` and `BOT`.
- Each instance `oracle F x y` is a finite join of SEMI values.
- `IsSemi` is closed under binary joins, since `BOT <= I <= TOP` is a
  chain. So `rawSemi` fixes every instance, and the two meanings agree
  instance by instance.

### Q4. CODE as a closure

**Refuted, then repaired.** One check round, now called `CODE1`, is not
idempotent (`not_CODE1_idem`). The witness is uniform garbage: a behavior
that ignores the four case arguments of a code gives every code test the
same value `W`, so its clash is `W (W TOP)`. With `P = K^7 I` and
`x = K^7 P`, `CODE1 x = x | P` but `CODE1 (CODE1 x)` lies above `I`, and `I`
is not below `x | P` (apply TOP, then 14 BOTs). `CODE` is now
`closure CODE1`, so `CODE_idem` holds, the old laws `CODE_quote`,
`CODE_bot`, `CODE_top` and `CODE_pair` keep their names, and `QLESS_CODE`
holds.

The first step is to prove or refute idempotence:

```lean
theorem CODE_idem (x : Behavior) : app CODE (app CODE x) = app CODE x
```

- `clash` is monotone, and `clash x` is `TOP` once `x` passes two distinct
  code tests.
- A garbage `x` (an `x` that is not a code, BOT or TOP) may give an
  unexpected `clash x`. That case is the risk.

If the proof fails, replace `CODE` by its closure `closure CODE`. Then prove
`IsClosure` and transfer `CODE_quote`, `CODE_bot`, `CODE_top` and
`CODE_pair`, because fixed points of an extensive map are fixed by its
closure. Either way the oracle law follows from atoms applying `CODE`:

```lean
theorem QLESS_CODE (x y : Behavior) :
    QLESS x y = meaning qlessTable (ask (app CODE x) (app CODE y))
```

### Q5. The SKJO model and a rule mirror

**Done for oracle.theory** in `Hstar/Pomagma/Oracle.lean`: the rules
`rule_qless_pass`, `rule_qless_fail`, `rule_qless_le_I`, `rule_qless_closed`,
`rule_qless_bot`, `rule_qless_top`, `rule_qless_QT_bot`, `rule_qless_QT_top`,
`rule_qless_pair`, and `nless_I_bot`. Classes in these rules are behavior
constants, which is what CLOSED provides; `M_app_congr_left` and
`M_app_congr_right` replace a CLOSED class by its witness. The quoting.theory
`[E]` rules are `rule_eval_QT`, `rule_code_QT`, `rule_QT_nless_bot`,
`rule_top_nless_QT`, `rule_QT_flat` and `rule_code_pair`. The NORM rules are
`QAPP_H_QT` and `QUOTE_H_QT` in `Archive/Norm.lean`, over NORM alone.

New module `Hstar/Pomagma/Oracle.lean`. Classes are `OTerm`s over the
completed constant, and relations are read through `meaning qlessTable`:

```
LESS t u    meaning t <= meaning u
NLESS t u   not LESS t u
EQUAL t u   meaning t = meaning u
FIXES f x   EQUAL (APP f x) x
CLOSED t    exists b, meaning t = embed b
QT t        const (QT b), for CLOSED t with witness b
```

`QT` is well defined by injectivity of `embed`. State one named theorem per
rule of quoting.theory and oracle.theory in oracle_design.md, plus the fact
`NLESS I BOT`. Each rule reduces to Q1 to Q4 and `Completion.embed_le_iff`.
The NORM rules wait for Q7, which changes the constant. Q5 therefore states
the other rules first, over the QLESS-only model, and is restated once Q7
lands.

### Q6. Transfer of the existing theories to SKJO

**Partly done** in `Hstar/OracleTransfer.lean`.
- Family 1: `osem_le_of_forall_interp`.
- Family 2: `osem_app_le` and the order on `Completion`.
- Family 3: `osem_Y_le`, least-fixed-point induction over SKJO classes,
  and `osem_V_le`, the closure induction rule of closures.theory.
- Family 5: `osem_le_embed_bot_of_app_top`.
- Family 6: TOP is **not** compact (`not_compact_top`). The family
  `e | K e | ... | K^n e` with `e = \x. x BOT` is directed, no member is
  TOP (apply `n+1` BOTs), and `K^k e` passes every trace of length `k`
  because probes pad with TOP. The TOP rule still holds without a CLOSED
  premise: `embed_top_le_osem_of_app_bot` follows from pointwise
  extensionality, `osem_le_iff_app`.
- Family 4: `rule_finite_type` in `Pomagma/Oracle.lean`. If a closure `T`
  has finitely many fixed points, every SKJO class fixed by `T` is CLOSED
  with one of them as value, because a directed family with finitely many
  values attains its supremum. Instances: `rule_semi_cases` and
  `rule_bool_cases`.
- `rule_closed_app` proves the sk and join rule
  `CLOSED x  CLOSED y / CLOSED APP x y` over SKJO classes.
- `rule_comp_top`, `rule_comp_bot`, `rule_subs_top` and `rule_subs_bot`
  prove the COMP and SUBS reflection rules of order.theory from the APP
  ones and instance-wise `B` and `S` equations.
- `rule_tran_top`, `rule_tran_bot`, `rule_w_top` and `rule_w_bot` prove the
  TRAN and W reflection rules. This covers every reflection rule of
  order.theory.
- Family 7 needs no proof in this model: `NLESS` is `not LESS`, so each
  contrapositive of a proved rule holds classically.
- `rule_type_ext` proves type extensionality for every closure `T`: if
  `f` and `g` agree in order on the fixed points of `T`, then
  `LESS COMP f T COMP g T`. `rule_bool_ext` is the BOOL rule of
  types.theory in its four-case form.
- A per-rule table for all of pomagma's theories remains. The other
  types.theory extensionality rules (BOOOL, MAYBE, SUM, NUM, PROD) need the
  fixed-point characterizations of those types, or an induction for NUM.

Every rule in pomagma's `order`, `sk`, `join`, `closures`, `types` and `a`
theories must hold in the Q5 model, because variables range over classes
that call the oracle. Rule families and their routes:

1. **Identities without antecedents.** These follow instance by instance
   from their H* counterparts, through a lemma
   `meaning_le_of_forall_interp : (∀ o, interp o t ≤ interp o u) -> meaning t ≤ meaning u`.
2. **Monotonicity, transitivity and antisymmetry.** These are
   `osem_app_le` and order facts.
3. **Least-fixed-point induction**, `LESS APP f x x / LESS APP Y f x`.
   - Prove that `meaning (Y f)` is the supremum of the meanings of
     `f^n BOT`, swapping two suprema with `embed_fixed`.
   - Then induct with `osem_app_le`.
4. **Inhabitant case splits of finite types** such as SEMI and BOOL. A
   directed supremum of embedded values from a finite chain or lattice is
   attained, so the case split survives.
5. **Extensionality reflecting BOT**, `LESS APP f TOP BOT / LESS f BOT`.
   Every instance of `f TOP` is `BOT`, so every instance of `f` is `BOT`.
6. **Extensionality reflecting TOP**, `LESS TOP APP f BOT / LESS TOP f`.
   This needs compactness of TOP in the completion:
   `embed TOP <= sup of a directed family -> some member is TOP`.
   Prove it or find a directed family below TOP whose supremum is TOP. If
   compactness fails, the TOP rules must carry a CLOSED premise.
7. **Rules with NLESS antecedents** are contrapositives of the families
   above.

Record theorem names per family, as [pomagma-rules.md](pomagma-rules.md)
does for the SKJA rules.

### Q7. NORM and extensional QAPP and QUOTE

**Done for NORM alone** in `Hstar/Archive/Norm.lean`: `meaning_NORM_quote`,
`NORM_QT`, `NORM_congr`, `QAPP_H_QT` and `QUOTE_H_QT`. NORM is its own
completed constant, so no generalization of `OTerm` was needed. A joint
model with QLESS can complete the pair of both approximant families with
`tup`; that is not done.

1. **Several completed constants.** Generalize `OTerm` to constants indexed
   by a type `κ`, with approximants `X : ι → κ → Behavior` directed
   pointwise. The current results are the case `κ = Unit`. The continuity
   proofs are unchanged, because `interp` stays monotone in the family.
2. **NORM.** Its approximant for a finite set `F` of terms joins the tests
   `λc. eqC {t} (CODE c) (QT (denote t))` over `t ∈ F`. So
   `meaning (NORM {t}) = embed (QT (denote t))`.
3. **Targets:**

```lean
theorem QAPP_H_QT (f x : Behavior) :
    meaning (QAPP_H (QT f) (QT x)) = Completion.embed (QT (app f x))
theorem QUOTE_H_QT (x : Behavior) :
    meaning (QUOTE_H (QT x)) = Completion.embed (QT (QT x))
```

   Here `QAPP_H = NORM ∘ QAPP` and `QUOTE_H = NORM ∘ QUOTE`.
   - For `QAPP_H`: `QAPP (QT f) (QT x)` is the free code of
     `app (termOf f) (termOf x)`, so NORM sends it to `QT (app f x)`.
   - For `QUOTE_H`: `QUOTE (QT x)` is the free code of
     `quoteTerm (termOf x)`, whose denotation is `QT x` by
     `denote_quoteTerm`.

Two optional follow-ups:
- show that no behavior computes `QAPP_H` on codes, because it would decide
  H* equality;
- define NORM from QLESS by searching for the least equal code.

### Q8. The subtest oracle O

**Partly done.** Pointwise extensionality is `OTerm.embed_le_osem_iff`
and, for two SKJO terms, `OTerm.osem_le_iff_app`. Defining O and its rules
remains.

Derive the dissertation's `O {s} {t}` for a test `s` and an oracle test
program `t`:

```
pass part:   QLESS {\x. s x} {\o x. s x (t o x)}
error part:  each (\c. s (EVAL c) (t (EVAL c)))
```

- First prove the pointwise extensionality of the completed order on
  `OTerm`s:

```lean
theorem embed_le_meaning_iff (b : Behavior) (u : OTerm) :
    Completion.embed b ≤ meaning R u ↔
      ∀ c : Code, Completion.embed (app b (ofCode c)) ≤ meaning R (.app u (.const (ofCode c)))
```

  This works by splitting a trace into its first argument and the rest. The
  empty trace reduces to the argument `TOP`, because probes pad with `TOP`.
- Then check the dissertation's pass, fail and error rules and its typing
  rules for this definition, using the `testing-logic.md` verdict tables.
- Correction to the error part above: `each (\c. s x (t x))` with
  `x = EVAL c` also joins passes, so it is `I` whenever `s` and `t` both
  pass somewhere, even if `s` is not a subtest of `t`. Filter it to errors
  by applying the verdict to BOT, which sends `BOT` and `I` to `BOT` and
  keeps `TOP`: use `each (\c. s x (t x) BOT)`.

### Q9. Strength

**Open.**

- **Q9a (lower bound).**
  - Reduce well-foundedness of computable trees to `qlessTable`. For a tree
    code `e`, build a program with
    `m_node = \o c. [c is a child] o {I} {m_child}`, where `a = \c. [c is a
    child] I`.
  - Then `(a, m_node) ∈ qlessTable` holds iff the subtree is well-founded:
    the least fixed point answers `I` exactly on well-founded nodes.
  - This uses `PartrecCompiler` and Mathlib's computability. It needs no
    formal analytical hierarchy, and it gives Pi-1-1 hardness.
- **Q9b (upper bound).** `qlessTable` is Pi-1-1, and its total Boolean
  predicates are exactly Delta-1-1. Both need a formal analytical hierarchy,
  which Mathlib lacks, so this is deferred.

### Boundaries

These are not planned.
- Application of two arbitrary completed elements. Q5 only needs terms over
  constants with directed approximants.
- Codes modulo a theory T smaller than H*.
