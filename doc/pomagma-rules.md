# Pomagma reflection and cast rule audit

The original 49 rules, sixteen further unequal-count shortcuts, and the
2026-11-09 SKJA equations and refutations are proved in
[`Hstar/Pomagma/Rules.lean`](../Hstar/Pomagma/Rules.lean), under namespace
`Hstar.Pomagma.Rules`. No premise remains open for these rules; the four
comparisons associated with the SKJA gaps are refuted below.
The tables below give every named theorem; names omit that common namespace.
The source specifications are the sibling checkout's
`pomagma/theory/order.theory` and `pomagma/theory/types.theory`.
They are mathematical references, not build dependencies.

## Target and semantic scope

The statements hold in the concrete contextual H* observation quotient
`Hstar.Observation.Behavior`. `LESS` means its order, `EQUAL` means equality,
and `FIXES T x` means `app T x = x`. These are unconditional theorems
except for the explicitly displayed reflection hypotheses.
No new calculus axioms or unproved premises are used. They do not extend
application to arbitrary completed elements or identify a Scott/D∞ model.

Below, `f x` means application, `f ∘ g = λx. f (g x)`,
`SUBS f g = S f g = λx. f x (g x)`, `TRAN f x = C f x = λy. f y x`,
`W f x = f x x`, and `CI = C I = λx f. f x`.
`A f` is the admissible-pair binder: `ABIND r s. f r s`.
Every bound occurrence uses the same pair `(r,s)` satisfying `r ∘ s ≤ I`.

## Increasing automated coverage

See [the coverage workflow](pomagma-lean-workflow.md) for commands, local
proof cycles, and the interpretation of audit results.

The goal is for every fact and rule in Pomagma's shipped theories to pass
`make lean-test` with an audited proof. The checker generates propositions over
`Behavior` from the source rules. New source rules should pass automatically
when the shared tactic can use existing results. Put
reusable mathematics in the relevant Hstar modules and add small
statement bridges in [Hstar.Pomagma.Rules](../Hstar/Pomagma/Rules.lean).
Pomagma owns the interpretation of its syntax and the proof-search tactic.

Start with a failing sequent from `make lean-test` in the Pomagma checkout
and inspect its proposition in `lean/PomagmaVerify/Generated.lean`.
Check the exact hypotheses and conclusion against the existing library.
A failed search can be a missing import, a difference in statement shape,
or an open proof. For example, `FIXES SEMI I` says the cast `SEMI` fixes the
identity combinator `I`. Its proof already follows from
`rawSemi_eq_semiCandidate` and `semiCandidate_identity`. Import and
normalize such families together.

- For type casts and closures, start with the [type rule review](types-review.md),
  `closure_closure`, and `intersection_fixed_iff`. Use the defining equations
  to align the generated statement with the existing cast or closure theorem.
- For the admissible-pair binder `A`, start with `pair_le_aConstructor` and
  `aConstructor_callback_trace_iff`. Check how the compiled abstraction
  denotes the callback before proving a stronger algebraic law.
- For the remaining combinator, join, and order rules, use generic
  application and extensionality lemmas first. Treat divergence claims as
  separate proof obligations about contextual behavior.
- In Pomagma's tactic, apply `fixed_comp` in a directed step. This theorem
  rotates the two factors of a least fixed point, so repeated simplification
  can keep rotating the factors instead of terminating.

Validate a new Hstar lemma with the audit below, then rerun `make lean-test`
from the Pomagma checkout. Compare the passing sequents and proof time at
the same search budget.

## Source terms for polynomial signatures

`Hstar.Pomagma.Polynomial.IsSignature` is a unary predicate on a source
term. Given any finite list of constructor arities, `signatureTerm`
constructs one finite term containing the A generator and eraser as a
Church pair. The certificate ties both fields to the same signature.
Projection and application give `signatureCast` and `signatureErase`.
Their denotation equations hold for every signature, including the
empty signature.

`IsSignature.erase_cast` and `IsSignature.reject` supply uniform source
clauses for erasure and rejection. Rejection uses an actual negated
comparison of the erased input with identity. The head case
`signatureCast_head` gives one exact reducer equation for any closed
variable-headed program, including arbitrary payload programs. Its result
joins repaired payloads with a SEMI erasure obligation. This interface
certifies a descriptor supplied to the engine. Recognition and attachment
of certificates in Surveyor are downstream work.

## B commutes with V

`EQUAL COMP B V COMP V B` holds unconditionally in concrete contextual H*.
On arbitrary behaviors `f`, `g`, and `x`, it says that closing `g`
under postcomposition by `f` and then evaluating at `x` gives
`V f (g x)`. Evaluation at `x` takes a prefixed bound for the function
closure to a prefixed bound for the value closure. In the other direction,
the function sending `x` to `V f (g x)` is itself a prefixed bound.
Leastness in both directions gives
`Hstar.Observation.Behavior.b_comp_universe_eq_universe_comp_b`.

The original equation ending in `INL` follows by right composition.
The shorter source rule covers every input to `V`.
[ClosureLaws.lean](../Hstar/ClosureLaws.lean)

## Constant correspondence and signature bridges

| Pomagma | Lean behavior | Partial signature bridge | Internal slots |
| --- | --- | --- | --- |
| DIV | `div` | not needed for these compositions | — |
| SEMI | `rawSemi` | `semi_eq_partial` | `[0]` |
| UNIT | `unitCast` | — | — |
| BOOX | `rawBoox` | `boox_eq_partial` | `[1]` |
| PROOD | `rawProod` | `prood_eq_partial` | `[2]` |
| BOOOL | `rawBoool` | `boool_eq_partial` | `[0,0]` |
| MAAYBE | `rawMaaybe` | `maaybe_eq_partial` | `[1,0]` |
| SUUM | `rawSuum` | `suum_eq_partial` | `[1,1]` |
| BOOL | `boolCast` | — | — |
| MAYBE | `maybeCast` | — | — |
| SUM | `sumCast` | — | — |
| NUUM | `nuumCast` | — | — |
| NUM | `numCast` | — | — |

Each bridge equates the named behavior with `Polynomial.Partial.raw` of
its explicit `*Signature` definition. Entries are payload arities, wrapped
in `some`; `none` means an absent constructor. Slots are indexed in reverse
handler-application order: in a two-slot signature, slot 1 is applied first,
then slot 0. Thus MAAYBE's slot 1 is nullary NONE/K and slot 0 is unary
SOME/INR. SUUM's slot 1 is INL and slot 0 is INR. This corrects the task's
suggested internal ordering `[0,1]` for MAAYBE; the source generator and
all proposed rules are unchanged.

The BOOX total-polynomial bridge was already present as
`Observation.Behavior.rawBoox_eq_polynomial`, with
`booxArity = fun _ : Fin 1 => 1`. The new partial bridge composes it with
`Polynomial.Partial.raw_total`. The SEMI bridge reuses
`TypeConstruction.Examples.polynomial_semi`; the other total bridges use
`Polynomial.Cast.raw_eq`. Existing `booolCast`, `maaybeCast`, `suumCast`,
and `proodCast` supply their interfaces. SEMI equals `semiCandidate` by
`Observation.Behavior.rawSemi_eq_semiCandidate`.

## Shared combinator verification lemmas

The theorems `b_app_sup`, `c_app_sup`, `s_app_sup`, and `w_app_sup`
prove that applying the respective combinators to a join distributes over
the two alternatives. The proof uses extensionality and preservation of
joins in the function position of application. The theorem
`app_bot_le_fixed` bounds the first application to bottom by the least
fixed point. These lemmas are in `Hstar.Pomagma.Rules`.

## A: reflection rules from order.theory

| Hypotheses | Conclusion | Theorem |
| --- | --- | --- |
| `TOP ≤ f BOT` | `TOP ≤ f` | `top_le_of_top_le_app_bot` |
| `f TOP ≤ BOT` | `f ≤ BOT` | `le_bot_of_app_top_le_bot` |
| `TOP ≤ f ∘ g`, `g BOT ≤ BOT` | `TOP ≤ f` | `top_le_of_top_le_comp` |
| `f ∘ g ≤ BOT`, `TOP ≤ g TOP` | `f ≤ BOT` | `le_bot_of_comp_le_bot` |
| `TOP ≤ SUBS f g`, `g BOT ≤ BOT` | `TOP ≤ f` | `top_le_of_top_le_subs` |
| `SUBS f g ≤ BOT`, `TOP ≤ g TOP` | `f ≤ BOT` | `le_bot_of_subs_le_bot` |
| `TOP ≤ TRAN f BOT` | `TOP ≤ f` | `top_le_of_top_le_tran_bot` |
| `TRAN f TOP ≤ BOT` | `f ≤ BOT` | `le_bot_of_tran_top_le_bot` |
| `TOP ≤ W f` | `TOP ≤ f` | `top_le_of_top_le_w` |
| `W f ≤ BOT` | `f ≤ BOT` | `le_bot_of_w_le_bot` |

Apply the displayed bounds at BOT or TOP and use monotonicity and
extensionality. Repeated application of the first two rules supplies the
SUBS/TRAN/W cases; bottom reflection also reuses
`Observation.Behavior.applyList_top_eq_bot_iff` at length one.
The hypotheses on `g` in COMP and SUBS are retained exactly as in Pomagma.

## B: A-commutation

Each theorem states `T (A f) = ABIND r s. T (f r s)`.
The explicit right-hand callback in Lean is `Algebra.comp (app (Algebra.denote .b) T) f`,
whose execution equation is `doublePost_apply`. Binary join preservation
suffices by `aBind_preservesJoin_comm`; no strictness premise is added.

| T | Theorem | Join-preservation witness |
| --- | --- | --- |
| DIV | `div_aBind` | `div_preservesJoin` |
| SEMI | `semi_aBind` | `semiCandidate_preservesJoin` and the SEMI bridge |
| BOOOL | `boool_aBind` | `rawBoool_preservesJoin` |
| BOOX | `boox_aBind` | `rawBoox_preservesJoin` |
| MAAYBE | `maaybe_aBind` | `rawMaaybe_preservesJoin` |
| SUUM | `suum_aBind` | `rawSuum_preservesJoin` |
| PROOD | `prood_aBind` | `rawProod_preservesJoin` |

## C: erasure and rejection

| Equation | Theorem |
| --- | --- |
| `W (BOOOL x) = SEMI (W x)` | `boool_erasure` |
| `(BOOX x) ∘ K = SEMI (x ∘ K)` | `boox_erasure` |
| `SUBS (MAAYBE x) K = SEMI (SUBS x K)` | `maaybe_erasure` |
| `W (SUUM x) ∘ K = SEMI (W x ∘ K)` | `suum_erasure` |
| `(PROOD x) ∘ (K ∘ K) = SEMI (x ∘ (K ∘ K))` | `prood_erasure` |

These specialize the existing `*Erase_raw*` theorems, with the source
combinators written out and SEMI stated as `rawSemi`. Three private
extensional equations translate MAAYBE, SUUM, and PROOD erasure into
S, W, and composition. Their underlying generic theorem is
`Polynomial.Cast.erase_raw`; see [the reduction audit, C3.4](a-reduction-audit.md#3-rejection).

| Unconditional disjunction | Theorem |
| --- | --- |
| `x ≤ K ⊔ INR TOP ∨ MAAYBE x = TOP` | `maaybe_envelope_or_top` |
| `x ≤ INL TOP ⊔ INR TOP ∨ SUUM x = TOP` | `suum_envelope_or_top` |
| `x ≤ PAIR TOP TOP ∨ PROOD x = TOP` | `prood_envelope_or_top` |

The disjunctions follow classically from `raw*_raise_of_not_le_envelope`.
They preserve Pomagma's meaning of premise-free multiple conclusions.

## D: ground facts and DIV absorption

| Equation | Theorem |
| --- | --- |
| `MAAYBE BOT = BOT` | `maaybe_bot` |
| `MAAYBE CI = INR TOP` | `maaybe_ci` |
| `PROOD A = A` | `prood_a` |
| `DIV ∘ SEMI = DIV` | `div_comp_semi` |
| `DIV ∘ BOOOL = DIV` | `div_comp_boool` |
| `DIV ∘ BOOL = DIV` | `div_comp_bool` |
| `DIV ∘ BOOX = DIV` | `div_comp_boox` |
| `DIV ∘ MAAYBE = DIV` | `div_comp_maaybe` |
| `DIV ∘ MAYBE = DIV` | `div_comp_maybe` |
| `DIV ∘ SUUM = DIV` | `div_comp_suum` |
| `DIV ∘ SUM = DIV` | `div_comp_sum` |
| `DIV ∘ PROOD = DIV` | `div_comp_prood` |
| `DIV ∘ NUUM = DIV` | `div_comp_nuum` |
| `DIV ∘ NUM = DIV` | `div_comp_num` |

The first three reuse `maaybeCast.bot`, `rawMaaybe_continuation`, and
`rawProod_aConstructor`. Each absorption is `TypeConstruction.IsClosure.div_comp`
applied to the corresponding `closure_*` and `*_bot` theorems. Strictness
for the three algebraic casts comes from `Polynomial.Cast.bot`.
All required closure witnesses, including BOOL, MAYBE, SUM, NUM, and NUUM,
already existed.

## E: composition by signature meet

| Equation | Theorem |
| --- | --- |
| `SEMI ∘ BOOX = DIV` | `semi_comp_boox` |
| `BOOX ∘ SEMI = DIV` | `boox_comp_semi` |
| `SEMI ∘ PROOD = DIV` | `semi_comp_prood` |
| `PROOD ∘ SEMI = DIV` | `prood_comp_semi` |
| `BOOX ∘ PROOD = DIV` | `boox_comp_prood` |
| `PROOD ∘ BOOX = DIV` | `prood_comp_boox` |
| `BOOOL ∘ SUUM = DIV` | `boool_comp_suum` |
| `SUUM ∘ BOOOL = DIV` | `suum_comp_boool` |
| `BOOOL ∘ MAAYBE = MAAYBE ∘ BOOOL` | `boool_comp_maaybe_comm` |
| `SUUM ∘ MAAYBE = MAAYBE ∘ SUUM` | `suum_comp_maaybe_comm` |

The first eight use `Polynomial.Partial.raw_comp_eq_meet` and
`Polynomial.Partial.raw_absent_eq_div`. Each pair has the same handler count
and no compatible slot, so its meet is all absent. The last two use
`Polynomial.Partial.raw_comp_comm`.

Two additional checked signature equations pin the surviving constructors:
`boool_meet_maaybe` gives `[none, some 0]`, sharing only slot 1 (NONE/K);
`suum_meet_maaybe` gives `[some 1, none]`, sharing only slot 0 (INR).
The equal-handler-count hypothesis of the generic composition theorem is
satisfied in every row. No unequal-count absorption claim is needed;
[the existing counterexample](a-reduction-audit.md) still applies there.

## F: unequal handler counts

For total signatures, `Polynomial.raw_comp_eq_div_iff` is an exact
decidable test. Write `a` for the outer signature with `m` handlers and
`b` for the inner signature with `n` handlers. A slot `i` of `b`
is compatible when some slot `j` of `a` satisfies both
`i + m = j + n` and `a j + n = b i + m`. Indices count from the last
handler, so the first equality selects the same position in application
order. The second equality balances the payload count after supplying
the outer handlers. The composite equals DIV exactly when no slot is
compatible. For a compatible slot, the inner constructor with all fields
BOT gives a nonbottom counterexample to DIV. For incompatible slots,
head inversion proves rejection on every payload, and constructor
density extends this to every cast input.

`IsDivComposition.eq_div` gives the corresponding unary rule on an
existing composition term. The sixteen previously checked equations
below are concrete instances. Different handler counts alone still
give no such conclusion.

| Equation | Theorem |
| --- | --- |
| `SEMI ∘ BOOOL = DIV` | `semi_comp_boool` |
| `BOOOL ∘ SEMI = DIV` | `boool_comp_semi` |
| `MAAYBE ∘ SEMI = DIV` | `maaybe_comp_semi` |
| `SEMI ∘ MAAYBE = DIV` | `semi_comp_maaybe` |
| `BOOOL ∘ PROOD = DIV` | `boool_comp_prood` |
| `MAAYBE ∘ PROOD = DIV` | `maaybe_comp_prood` |
| `SUUM ∘ PROOD = DIV` | `suum_comp_prood` |
| `BOOX ∘ BOOOL = DIV` | `boox_comp_boool` |
| `BOOX ∘ SUUM = DIV` | `boox_comp_suum` |
| `BOOX ∘ MAAYBE = DIV` | `boox_comp_maaybe` |
| `BOOOL ∘ BOOX = DIV` | `boool_comp_boox` |
| `SUUM ∘ BOOX = DIV` | `suum_comp_boox` |
| `MAAYBE ∘ BOOX = DIV` | `maaybe_comp_boox` |
| `PROOD ∘ BOOOL = DIV` | `prood_comp_boool` |
| `PROOD ∘ SUUM = DIV` | `prood_comp_suum` |
| `PROOD ∘ MAAYBE = DIV` | `prood_comp_maaybe` |

See [the operational task audit](operational-task-audit.md) for the generic
constructor-rejection criterion and the distinct required arity equations.

The last nine rows settle R1, the remaining BOOX/PROOD cross shortcuts in
`pomagma/reducer/affine.cpp` (`app_boox`, `app_prood`, `app_boool`,
`app_suum`, and `app_maaybe`). Each equation holds on all concrete inputs,
including arbitrary constructor payloads. None needs removal.

The three rows with BOOX as the inner cast use
`Polynomial.valid_one_handler_at_two_handlers`: a one-handler constructor
with n payloads could pass a two-handler erasure only if the first handler's
arity were n + 1. Here n = 1, whereas the first handler's arity is 0 or 1.
The other six use the new
`Polynomial.valid_two_handlers_at_one_handler`: a two-handler constructor
could pass a one-handler erasure of arity n only if its payload count were
n + 1. BOOX and PROOD require 2 and 3 payloads respectively, whereas the
inner constructors have 0 or 1. A constructor selecting the second handler
is rejected already by the BOT test. These are necessary conditions only;
they do not assert sufficiency for other signatures.

The existing `Polynomial.cast booxArity` supplies BOOX's cast interface;
its raw behavior is definitionally `rawBoox`, so no new implementation or
bridge is needed. Both composition helpers invoke
`Cast.comp_eq_div_of_rejects_constructors`, using strictness, preservation
of TOP, and constructor density to cover arbitrary inputs. They do not
distribute an arbitrary function over joins. The hand-computed erasures
in R1 agree with the constant-handler evaluation contracts used here.

## G: SKJA gaps of 2026-11-09

Both requested equations hold unconditionally:

| Equation | Theorem |
| --- | --- |
| `SUUM I = INL TOP` | `suum_i` |
| `NUUM (INR x) = INR (NUUM x)` | `nuum_inr` |
| `MAAYBE I = TOP` | `maaybe_i` |
| `NUUM I = TOP` | `nuum_i` |
| `NUUM (INR I) = INR TOP` | `nuum_inr_i` |

P1 is an instance of the new `Polynomial.Cast.head_round_eq`: for any
finite signature, a finite Böhm head with exactly the selected constructor's
payload arity is cast to that constructor with every handler occurrence in
the payloads replaced by TOP. No handler-independence hypothesis is needed.
The theorem combines `head_round_upper` with `head_round_lower`; the latter
uses one exact section throughout the payloads and the observation context.
For I, the two-handler body is `h₁ h₀`, so the repaired result is `INL TOP`.
This theorem uses finite Böhm payloads. The later
[`Cast.repairHead_spec`](../Hstar/Polynomial/HeadRepair.lean) covers arbitrary
payload programs in closed variable-headed normal forms.

P2 reuses `Observation.Behavior.nuumCast_inr_eq`. Monotonicity and the
existing fixed-point theorem `nuumCast_inr` give the upper bound.
The successor disambiguator in `nuumCast_unfold` gives the lower bound,
since the intersection dominates its disambiguator on every input.
There is no fixed-point premise on x. MAAYBE rejects I by its erasure test;
NUUM dominates MAAYBE and therefore rejects I too.

All four proposed comparisons are false, with explicit finite witnesses:

| Refuted comparison | Witness input | Theorem |
| --- | --- | --- |
| `SUUM ≤ SEMI` | `I` | `suum_not_le_semi` |
| `SUUM ≤ UNIT` | `I` | `suum_not_le_unit` |
| `NUUM ≤ MAAYBE` | `INR I` | `nuum_not_le_maaybe` |
| `NUUM ≤ MAYBE` | `INR I` | `nuum_not_le_maybe` |

For the first two, applying the outputs to I and BOT separates `INL TOP`
from I: the results are TOP and BOT. For the last two, applying the outputs
to BOT, I, and BOT separates `INR TOP` from `INR I` in the same way.
These are checked contextual-order refutations, not bounded-search failures.

## H: SKJA constructor and fixed-point rules of 2026-11-23

All clauses below hold in concrete contextual H*. Free variables range
over arbitrary closed behaviors. The Lean counterparts are in
`Hstar.Observation.Behavior`, where `box a` is CI applied to `a`,
`rawBoox` and `rawSuum` are the casts, and `leastFixedPoint_apply`
identifies application of Y with `fixed`. The atlas inspection found
stored instances with one proved direction and one unknown direction.
[Atlas inspection](../../pomagma-private/doc/debugging_incompleteness.md)

### Constructor payload rounding

```text
EQUAL APP BOOX SUBS I g APP CI APP g TOP
EQUAL APP BOOX FUN f FUN x APP APP f APP APP p f x x APP CI APP APP p TOP TOP
EQUAL APP SUUM FUN f FUN g APP f APP APP p f g APP INL APP APP p TOP TOP
EQUAL APP SUUM FUN f FUN g APP g APP APP p f g APP INR APP APP p TOP TOP

LESS SUBS I g x
--------------------------------------------------
LESS APP CI APP g TOP APP BOOX x
```

| Clause in order above | Lean theorem |
| --- | --- |
| BOOX of SUBS I g | `rawBoox_subs_identity` |
| BOOX with a forwarded answer argument | `rawBoox_forwarded` |
| SUUM with the left handler | `rawSuum_left_head` |
| SUUM with the right handler | `rawSuum_right_head` |
| BOOX lower-bound sequent | `box_app_top_le_rawBoox` |

`Polynomial.Cast.round_unaryProgramHead` uses
`Polynomial.Cast.repairProgramHead_spec` on the selected handler.
Supplying each handler with a constant answer gives identity by
extensionality, even with forwarded answer arguments. Hence the erasure
contribution is BOT. In the forwarded equation, the final application to
`x` forwards the answer argument, and the occurrence inside `p f x` is
rounded to TOP. Both SUUM statements use the same constructor-head proof.
[Polynomial/HeadRepair.lean](../Hstar/Polynomial/HeadRepair.lean)

`rawBoox_w`, `rawSuum_wb`, and `rawSuum_ci` use `p = F`, `p = I`,
and `p = K` in the corresponding equations. The lower-bound sequent is
rounding followed by monotonicity. In `rawBoox_y`, set
`g = TRAN I BOT` and `x = Y`. The sequent's premise follows from the
second bottom-based unfolding of `Y f`. The upper bound follows from
unfolding `Y f`, monotonicity, and BOOX fixing `CI TOP`.
[Pomagma/Rules.lean](../Hstar/Pomagma/Rules.lean)

### Least fixed points of compositions

```text
EQUAL APP Y COMP f f APP Y f
EQUAL APP Y COMP f g APP f APP Y COMP g f
```

`fixed_comp_self` and `fixed_comp` prove the two equations. For rolling,
write `a = Y (f ∘ g)` and `b = Y (g ∘ f)`. Then `g a` is fixed by
`g ∘ f` and `f b` is fixed by `f ∘ g`. Leastness gives `b ≤ g a` and
`a ≤ f b`, and monotonicity gives `f b ≤ a`. Setting `g = f` makes
`Y (f ∘ f)` a fixed point of `f`, and `Y f` is fixed by `f ∘ f`.
Leastness in both directions gives the square equation.
[LeastFixedPoint.lean](../Hstar/LeastFixedPoint.lean)

### Numeral steps and their invariant

```text
FIXES NUM n   EQUAL APP APP n BOT BOT BOT
--------------------------------------------------
EQUAL APP SUCC n APP INR n

FIXES NUM n   EQUAL APP APP n BOT BOT BOT
--------------------------------------------------
FIXES NUM APP INR n
```

`numSucc_eq_inr_of_fixed` and `numCast_inr_of_fixed` are the local Horn
clauses. The generic `fixed_eq_of_invariant` proves `Y f = Y g`
from `P BOT`, preservation of `P` by `f`, and agreement of the steps on
`P`. Induction equates the bottom-based unfoldings, and
`fixed_isLUB_unfold` identifies their least upper bounds.
[Num.lean](../Hstar/Num.lean),
[FixedPointApproximation.lean](../Hstar/FixedPointApproximation.lean)

`fixed_numSucc_eq_fixed_inr` instantiates the generic theorem with
`P n := NUM n = n ∧ n BOT BOT = BOT`. BOT satisfies `P`, INR preserves it,
and SUCC agrees with INR there. In `numCast_fixed_inr`,
`fixed_context_le_iff_unfold` passes the unfolding supremum through NUM,
and each INR iterate is NUM-fixed. This proves `NUM (Y INR) = Y INR`
for the existing leastness sequent in `order.theory`.
[Pomagma/Rules.lean](../Hstar/Pomagma/Rules.lean),
[ConjugationCompleteness.lean](../Hstar/ConjugationCompleteness.lean)

## Reproduction and dependencies

```sh
lake build Hstar.Pomagma.Rules
lake test
lake env leanchecker Hstar.Pomagma.Rules
lake env leanchecker --fresh Hstar.Pomagma.Rules
```

`Test/Headlines.lean` pins all 56 earlier rule statements, the nine R1
shortcuts and their new arity obstruction, the two shared-slot equations,
the nine SKJA equations/refutations above, and the two supporting rounding
and NUUM theorems, together with their axiom lists.
Regenerate it with
`python3 scripts/headlines.py` after an intentional statement change.
The SKJA constructor and fixed-point statements and their axiom lists are
pinned in the same file. The recorded checks passed with warnings as
errors. The pinned axiom audit uses only Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`.
Fresh replay checks the imported declarations too, using Lean's kernel;
it is not an implementation-independent verifier.
