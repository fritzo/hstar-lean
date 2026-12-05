# Audit of reduction claims for A (C1–C6)

This file was `a-reduction-conjectures.md` until 2026-11-11. It records the
first round of claims about reducing A, nearly all now proved or refuted.
The proposed generic-pair semantics of ABIND is in
[a-reduction.md](a-reduction.md), and its open conjectures are in
[a-reduction-conjectures.md](a-reduction-conjectures.md).

These claims support a planned reduction rule for A in Pomagma's term
reducer. The design is in
`../pomagma-private/doc/type_constructor_design.md`; its literature review is
`../pomagma-private/doc/types_review.md`. The reducer needs rewrite rules
with known soundness direction. Some rules are equations, some are upper
bounds that hold for every admissible pair, and some are lower bounds that
hold for one particular pair. Statuses below distinguish checked semantic
contracts from proposed syntax algorithms.

Status labels follow [ideas.md](ideas.md):

- **Proved**: checked in Lean, with the theorem named.
- **Checked by hand**: a short calculation given here, not yet in Lean.
- **Hunch**: plausible, but not checked.
- **Incorrect**: refuted, with a counterexample.

## Checked scope and next obligations

Unqualified behavior theorem names below are in
`Hstar.Observation.Behavior`; closure interfaces are in
`Hstar.TypeConstruction`. SKJ means finite terms built from S, K, J, and
application. Every theorem concerns the concrete contextual quotient,
not application on arbitrary elements of its order completion.

| Claims | Checked status |
| --- | --- |
| C1.1–C1.3 | Binder equations and a strict sharing witness (`AReduction`). |
| C1.4 | Join-preserving functions and every polynomial cast commute with A; `PROOD A = A` (`AJoin`). |
| C2.1, C2.2, C2.4 | Upper rules, semantic acceptance contract, fusion (`AReduction`). |
| C2.3 | Full upper-bound confluence is refuted (`AUpperRewriting`). |
| C3.1–C3.3 | Semantic rejection contracts and incomplete probes (`AReduction`, `AReductionExamples`). |
| C3.4 | Exact polynomial erasure to SEMI, all five named instances, and output trichotomy (`PolynomialErasure`, `AlgebraicTypes`, `Boox`, `Boool`). |
| C4.1–C4.4, C4.6 | Closure range, arrow, and composition laws (`CastComposition`). |
| C4.5 | Equal-count partial-signature meet and all-absent DIV are proved (`PartialPolynomialTypes`); the unequal-count clause is refuted (`PolynomialCompositionCounterexample`). |
| C5.1 | Existing V interface is complete (`BasicTypes`, `TypeClosure`). |
| C5.2 | Dependent constructor is a closure (`DependentTypeClosure`); typing soundness and term translation remain open. |
| C5.3 | Literal nonnumeral inhabitant is proved (`ClosureChurchType`); nondeterministic data correctness is a different question. |
| C5.4 | Nonexistence of a universal retraction remains open. |
| C6.1 | Divergence-biorthogonal range characterization is refuted (`DivergenceBiorthogonal`). |

Dependency plan: binder laws and sharing, then closure composition, then
counterexample audits, then polynomial constructor compatibility. These
steps are checked. Partial polynomial signatures and their equal-count meet law are now
checked too; unequal-count absorption is refuted. The remaining open
claims are typing soundness with a specified term translation (C5.2) and
nonexistence of a universal retraction (C5.4). They are tracked as T4.2 and
T4.3 in [todo.md](todo.md).

## Conventions

Application is juxtaposition, and `λx. M` abstracts the variable x in M.
`I x = x`, `K x y = x`, `S f g x = f x (g x)`, and `J x y = x ⊔ y`
define identity and the three combinators. `r ∘ s = λx. r (s x)` is
composition; `⊔` is nondeterministic binary join. `range t` is
`{t x | x is a behavior}`. Idempotence of t means `t ∘ t = t`; a closure
is also extensive, meaning `x ⊑ t x` for every x. DIV is the greatest
strict function (a function sending bottom to bottom). V is the
least-closure operator, and `P a b = V (a ⊔ b)` is closure intersection.
`⟨r,s⟩ = λf. f r s` is a Church pair. Indexed pairs are independent unless
stated otherwise. A list such as `z₁…zₙ` denotes finitely many arguments.
`Γ ⊢ a : A` is a typing judgment under assumptions Γ; `⟦·⟧` denotes a
chosen interpretation. `ν` is the fresh-type binder notation in the cited
work; NUWRAP names moving that binder through a lambda. SEMI, BOOOL,
PROOD, MAAYBE, and SUUM are the named polynomial casts defined in the
[basic type guide](basic-types.md).

`x ⊑ y` is observational order, `⊤` and `⊥` are TOP and BOT, and pairs are
retraction-first. A pair `(r,s)` is admissible when `r ∘ s ⊑ I`. Following
`../pomagma-private/pomagma/theory/a.theory`, `ABIND r s. M` abbreviates
`A (λr s. M)`. A *transport* is a generator g with `g I I = I`; the
polynomial generators and the hereditary positive actions are transports.

The basic tool is the head-context theorem
`A/Applications.lean::aConstructor_head_le_iff`:

```text
A f x₁ … xₙ ⊑ z   ↔   ∀ admissible (r,s).  f r s x₁ … xₙ ⊑ z.
```

## 1. Binder laws

**C1.1 (NUWRAP).** `ABIND r s. λy. M = λy. ABIND r s. M`. **Proved:** `aBind_head` in `Hstar/A/Reduction.lean`.
The theorem accepts any extensionally equal callback after application.
By η, the left side equals `λy. A (λr s. λy. M) y`. By the head-context law
this is `λy. A (λr s. M)`. This is the rule
`νX. λy.t → λy. νX. t` of Ahmed, Findler, Siek and Wadler (2011).

**C1.2 (constant body).** If r and s are not free in M, then
`ABIND r s. M = M`. **Proved:** `aBind_constant`. Every pair gives M, and the set of
admissible pairs is nonempty.

**C1.3 (no commutation into arguments).** There are M and a context with two
holes for which `ABIND r s. ⟨M, M⟩ ⊏ ⟨ABIND r s. M, ABIND r s. M⟩` strictly.
**Proved:** `aBind_duplicate_strict`. Take `M = ⟨r,s⟩`. The finite terms
`Term.duplicateBoundPair` and `Term.crossBoundPairTest` implement the
shared pair and its separating callback. The callback is
`T p q = (p K) ((q (K I)) ⊥)`, where `K x y = x` and `I x = x`.
On duplicated `⟨r,s⟩` this gives `r (s ⊥) = ⊥`, so the shared binder
applied to T is bottom (`aBind_duplicate_test`). Independently choose
`(DIV,⊥)` in the first field and `(⊥,⊤)` in the second: T gives
`DIV ⊤ = ⊤`. Monotonicity proves the strict comparison.
Non-directedness alone was not a sufficient proof of this particular claim.
Neis, Dreyer and Rossberg (2011) describe a related sharing phenomenon.

**C1.4 (join-preserving argument contexts).** If g preserves binary joins,
then `g (A f) = ABIND r s. g (f r s)`. **Proved:**
`aBind_preservesJoin_comm` in [`Hstar/A/Join.lean`](../Hstar/A/Join.lean).
The exact statement, in namespace `Hstar.Observation.Behavior`, is:

```lean
theorem aBind_preservesJoin_comm (f g k : Behavior) (hg : PreservesJoin g)
    (hk : ∀ r s, app (app k r) s = app g (app (app f r) s)) :
    app g (app aConstructor f) = app aConstructor k
```

Here `PreservesJoin g` means `g (x ⊔ y) = g x ⊔ g y`. The callback k is
supplied extensionally. No strictness of g is assumed: admissible pairs
include `(I,I)`, so the family of instances is nonempty. All application
is on concrete contextual behaviors; this does not define application on
arbitrary completed elements.

For the right-to-left inequality, each `f r s ≤ A f`, so monotonicity and
the binder least-upper-bound law suffice. For the other inequality,
`PreservesJoin.app_le_of_trace_cover` in
[`Hstar/JoinContinuity.lean`](../Hstar/JoinContinuity.lean) transports the
exact trace cover through g. Its proof uses the family
`{y | g y ≤ A k}`. This family is nonempty, using `(I,I)`, and is closed
under binary joins by `hg`. It covers every trace of `A f` by
`aConstructor_callback_trace_iff` and the individual instance bounds.
`context_profile_cover` then transfers every observation through g to
one member of this directed family. The proof preserves a single common
argument through all demands made by the context.

The corollaries `aBind_polynomial_comm` and `aBind_cast_comm` give the law
for every finite Church polynomial signature and every implementation of
the polynomial cast interface, respectively. They use `raw_preservesJoin`
and `Cast.preservesJoin_all`. Thus the law applies to DIV, SEMI, BOOOL,
BOOX, MAAYBE, SUUM, and PROOD via their existing join-preservation results.

`rawProod_aConstructor` proves `PROOD A = A`: `aBind_pair` gives
`A PAIR = A`, each Church pair is fixed by PROOD
(`ProodNatural.pair`, `ProodNatural.fixed`), and C1.4 moves PROOD through
the binder. No equality of either older generated-pair candidate with A
is used.

C1.3 is the counterexample when join preservation is dropped. With
`f r s = ⟨r,s⟩` and `g p = ⟨p,p⟩`, the claimed equation would identify
`⟨A,A⟩` with `A duplicateBoundPair`; `aBind_duplicate_strict` proves a
strict inequality instead.

Reproduce the checks with:

```sh
lake build Hstar.A.Join
lake test
lake env leanchecker Hstar.A.Join
lake env leanchecker --fresh Hstar.A.Join
```

The main equation, both uniform polynomial corollaries, and `PROOD A = A`
are pinned with their axiom lists in `Test/Headlines.lean`.

## 2. Acceptance by upper-bound rewriting

**C2.1 (upper-bound rules).** For every admissible pair and all y, y₁, y₂:

```text
r (s y) ⊑ y        s y₁ ⊔ s y₂ ⊑ s (y₁ ⊔ y₂)        r ⊑ DIV        s ⊑ ⊤
```

**Proved:** `aBind_upper_rules`. The first is admissibility, the second is monotonicity
of s, and the last two are in `a.theory`.

**C2.2 (acceptance lemma).** Let g be a transport and U a term obtained from
`g r s x` by β-reduction and the rules of C2.1, read left to right as upper
bounds. If `U ⊑ x`, then `A g x = x`. **Proved as a semantic contract:** `aBind_accept` takes the transport
identity and the upper-bound premise for every admissible pair. A syntactic
rewriting checker and its soundness proof are not supplied by this theorem.
The upper bound follows from `aConstructor_head_le_iff` with z = x. The lower bound comes from
the pair `(I,I)`, since `g I I x = x`.

Examples, where β-reduction followed by `r (s y) ↝ y` reaches x:

```text
PROOD   r (x (λu v. s (f u v)))     x = λf. f a b       ↝ f a b
Church  r (x (s∘h∘r) (s z))         x = λh z. h (h z)   ↝ h (h z)
```

**C2.3 (normal forms of r/s words).** Orient the rules of C2.1, together
with `rᵢ (sⱼ y) ↝ ⊤` for independent pairs i ≠ j, as a rewrite system on
words in rᵢ and sᵢ. Its normal forms are a composite of sections after a
composite of retractions, or ⊤, and it is confluent and terminating.
**Incorrect for the full upper-bound rules as stated.** Already for one
pair, `r (s y) ↝ y`, but weakening the section and retraction also gives
`r (s y) ↝ r ⊤ ↝ DIV ⊤ ↝ ⊤`. The endpoints y and top are irreducible;
for y = bottom they are also semantically distinct.
`AUpperRewriting.cancellation_fork` and `upper_rewriting_not_confluent`
check this in a unary-word syntax, and `Step.sound` and `steps_sound`
prove soundness of every step and sequence. The section rule here is the
head bound `s y ↝ ⊤`, obtained from `s ⊑ ⊤` and `⊤ y = ⊤`.
Adding other word rules cannot join these constant endpoints without
changing the claimed normal forms.

A restricted system using only matching cancellation and mismatching-pair
weakening, with explicit rules for top, is proved terminating and confluent
in `Archive/AIndexedRewriting.lean`; its exact rules are recorded in
[the task audit](operational-task-audit.md). The
polycyclic monoid of Nivat and Perrot (1970) and Girard's dynamic algebra
concern algebraic word systems; they do not make arbitrary upper-bound
weakening confluent. Henglein (1994, Prop. 25) proves a related
negative;neutral;positive factoring for coercions.

**C2.4 (fusion by well-splitness).** Suppose every occurrence of s in a body
M is the argument of exactly one occurrence of r, and every r has such an
argument, so that `M = f (r∘s)` for some f with r, s not free. Then
`ABIND r s. M = f I`. **Proved:** `aBind_fusion`, matching `a.theory`'s rule
`A (λr s. f (r∘s)) = f I`. A sufficient beta-stable syntactic criterion
is now checked by
`AFusionSyntax.check_iff`, `BetaStep.preserves_fused`, and
`Fused.aBind_fusion`; see [the task audit](operational-task-audit.md).
Danos and Regnier's well-splitness
(1993, Def. 4) is the analog. Henglein (1994, §3.3) shows that duplication and
discarding break confluence of related coercion rewriting.

## 3. Rejection

**C3.1 (tamper at head).** If `M = λz₁…zₖ. s N₁…Nₙ`, then `ABIND r s. M = ⊤`. If
`M = λz₁…zₖ. rⱼ (sᵢ N) N₁…Nₙ` for independent bound pairs i ≠ j, then the nested
binder is ⊤. **Proved as semantic contracts:** `aBind_section_head` handles any finite
head argument list, and `aBind_nested_top` composes the two independent
witnesses. Lambda prefixes are handled by extensionality, applying the
contract for every tuple of bound arguments. Use `(⊥,⊤)` for the first case.
For the second, use `(⊥,⊤)` for i and `(DIV,⊥)` for j, so that the head
reduces to `DIV ⊤ = ⊤`. Monotonicity in the remaining occurrences finishes
the argument. This is the rule `νX. (v : X⇒?) → blame` of Ahmed et al. (2011).

**C3.2 (tamper in argument position fails).** The rules of C3.1 do not hold
when the offending occurrence is in argument position:
`ABIND r s. λy. y (s M) ⊑ λy. y ⊤ ≠ ⊤`. **Proved:** `aBind_argument_section` gives equality with `λy. y ⊤`,
and `aBind_argument_section_ne_top` separates it from top by applying it
to bottom. The upper bound uses `s ⊑ ⊤` from C2.1.

**C3.3 (seed probes are incomplete).** For SEMI's generator
`g r s x h = r (x (s h))` and x = K, each of the seed pairs below gives at
most K, although `SEMI K = ⊤`. **Proved:** `reductionSeedProbes_incomplete` in
`Hstar/Counterexamples/AReductionProbes.lean`, with separate exact equations
`semiKProbe_identity`, `semiKProbe_strictness`, `semiKProbe_safety`,
`semiKProbe_single`, and `semiKProbe_double`. These equations check the
following table. `rawSemi_k` checks full rejection, and K is separated from
top by applying it to bottom.

| Pair | `r (K (s h))` | As a function of h |
|---|---|---|
| (I, I) | `λb. h` | K |
| (DIV, ⊥) | `DIV (λb. ⊥) = ⊥` | ⊥ |
| (⊥, ⊤) | ⊥ | ⊥ |
| (C I ⊤, K) | `(λb. K h) ⊤ = K h` | K |
| (λz. z ⊤ ⊤, K ∘ K) | `(λb. K (K h)) ⊤ ⊤ = K h` | K |

Rejection therefore needs either the erasure reduction of
`Polynomial/Erasure.lean` or other witnesses, such as the `(push,pull)` used
in `Church/NumeralCast.lean::raw_diagonal_top`. A reducer cannot rely on a
small fixed menu of probes.

**C3.4 (exact equational erasure). Proved:** for every finite signature
`arity : Fin m → Nat`, every `cast : Polynomial.Cast arity`, and every
concrete behavior f, `Polynomial.Cast.erase_raw` states

```lean
Polynomial.erase arity (app cast.raw f) =
  app semiCandidate (Polynomial.erase arity f)
```

Erasure E supplies each handler the same answer z, wrapped in as many
constant-function binders as its payload arity. Thus `E (T f) = SEMI (E f)`.
The theorem has no validity premise and includes the empty signature.
`rawSemi_eq_semiCandidate` gives the equivalent equation with `rawSemi`.
The lower inequality is `Cast.semi_erase_le_erase_raw`: each generated
SEMI conjugation is the erasure of an admissible cast instance. For the
upper inequality, apply the cast's exact head supremum law to the constant
handlers. Each instance erases to `r ∘ E f ∘ s`, bounded by SEMI through
`admissible_conjugation_le_semiStep`. No argument-position distribution
over joins or continuity premise is used.

The named equations are `maaybeErase_rawMaaybe`, `suumErase_rawSuum`,
and `proodErase_rawProod` in `AlgebraicTypes.lean`, `booxErase_rawBoox`
in `Boox.lean`, and `booolErase_rawBoool` in `Boool.lean`. They validate
these equational macro shapes (signatures list handler application order):

```text
EQUAL COMP APP BOOX x K          APP SEMI COMP x K           # [1]
EQUAL COMP APP PROOD x COMP K K  APP SEMI COMP x COMP K K    # [2]
EQUAL SUBS APP MAAYBE x K        APP SEMI SUBS x K           # [0,1]: x z (K z)
EQUAL COMP APP W APP SUUM x K    APP SEMI COMP APP W x K     # [1,1]: x (K z) (K z)
EQUAL APP W APP BOOOL x          APP SEMI APP W x            # [0,0]: x z z
```

These are semantic equalities for the existing finite SKJ casts; installing
them in Pomagma's source theory or macro compiler is separate work.
Invalidity (`E f ≰ I`) gives `E (T f) = TOP` by SEMI rejection, then
`erase_reflect_top` gives `T f = TOP`. This is the equation-only form of
`Cast.rejects_invalid`, usable without an envelope disjunction.

`Polynomial.Cast.erase_trichotomy` also proves

```text
T f = TOP ∨ T f = BOT ∨ E (T f) = I.
```

The proposed caveat that bottom reflection fails for arbitrary f is
incorrect in this contextual quotient: `Polynomial.erase_reflect_bot`
proves `E f = BOT → f = BOT` for every concrete f, before casting. Set z
to TOP; every constant handler is TOP, and
`applyList_top_eq_bot_iff` reflects bottom through any finite stack of TOP
arguments. The trichotomy follows immediately from SEMI's three outputs
and reflection of top and bottom. It classifies erased answers, not payloads
or finite constructor representations of arbitrary outputs.

These results resolve the erasure tasks formerly in `todo.md`. The
statements and axiom lists are pinned in `Test/Headlines.lean`: the main
equation, trichotomy, and named instances use only `propext`,
`Classical.choice`, and `Quot.sound`; bottom reflection uses only `propext`
and `Quot.sound`. Reproduce with:

```sh
lake build Hstar.Polynomial.Erasure Hstar.AlgebraicTypes Hstar.Boox Hstar.Boool
lake test
lake env leanchecker --fresh Hstar.AlgebraicTypes
lake env leanchecker --fresh Hstar.Boox
lake env leanchecker --fresh Hstar.Boool
```

Fresh replay includes the imported generic erasure theorems and uses Lean's
kernel, rather than an implementation-independent verifier.

## 4. Composition of casts

**C4.1 (image inclusion).** For closures a and b:
`b ⊑ a ⇔ a ∘ b = a ⇔ b ∘ a = a ⇔ range a ⊆ range b`. **Proved:** `IsClosure.comp_eq_left_iff`, `IsClosure.comp_eq_right_iff`,
and `IsClosure.range_subset_iff` in `Hstar/CastComposition.lean`.
Berline (1992, Cor. 4.4) gives the same statement.

**C4.2 (DIV absorbs).** If t is a closure with `t ⊥ = ⊥`, then
`DIV ∘ t = t ∘ DIV = DIV`. **Proved:** `IsClosure.div_comp` and `IsClosure.comp_div`, with strictness
`t ⊥ = ⊥` as an explicit hypothesis. `t x ⊒ x` and `t ⊥ = ⊥`
imply that `t x` converges exactly when x does. Moreover t fixes ⊥ and ⊤,
which are the values of DIV.

**C4.3 (arrows compose structurally).** With `a → b = λf x. b (f (a x))`,
`(a → b) ∘ (c → d) = (c ∘ a) → (b ∘ d)`. **Proved:** `TypeConstruction.arrow_comp`, without closure hypotheses.
For the next statement assume a, b, c, and d are closures. If
`range a ⊆ range c` and `range b ⊆ range d`, then
`(a → b) ∘ (c → d) = a → b` by C4.1
(`IsClosure.arrow_comp_eq`).

**C4.4 (arrow covariance).** For closures a₁, a₂, and b, if `range a₁ ⊆ range a₂`, then
`range (a₁ → b) ⊆ range (a₂ → b)`. **Proved:** `IsClosure.arrow_range_covariant`. If `f = b ∘ f ∘ a₁`,
then `(a₂ → b) f = b ∘ f ∘ a₁ ∘ a₂ = b ∘ f ∘ a₁ = f`. This is the covariance
noted by Scott and by Findler and Blume (2006, Thm. 1).

**C4.5 (meet of polynomial signatures).** Extend signatures to *partial*
signatures, whose handler slots may lack a constructor. For partial
signatures σ and τ with the same number of slots, define `σ ⊓ τ` by keeping
the slots where both have the same arity, and making all other slots absent.
Then `Polynomial.raw σ ∘ Polynomial.raw τ = Polynomial.raw (σ ⊓ τ)`, and a
signature with every slot absent gives DIV. Signatures with different numbers
of slots compose to DIV. **Proved for equal handler counts; incorrect for unequal counts.**
`Polynomial.Partial.raw_comp_eq_meet` in `Hstar/PartialPolynomialTypes.lean`
checks the displayed equation for arbitrary finite partial signatures.
`Signature m` is `Fin m → Option Nat`: `some n` denotes n payloads and
`none` denotes an absent constructor. `meet` keeps equal present arities
and marks every other slot absent.

The finite implementation is explicit: `Partial.term σ` composes the
total cast with absent slots filled by arity zero and the total cast with
absent slots filled by arity one. `Partial.raw_total` identifies total
signatures with the existing `Polynomial.raw` exactly, and
`Partial.raw_absent_eq_div` proves that any all-absent signature gives DIV.
`Partial.raw_isClosure` and `raw_comp_comm` give closure and commutation.
The intermediate theorem `Polynomial.raw_comp_eq_intersection` in
`Hstar/Polynomial/Composition.lean` proves the total-signature intersection
law. `Cast.constructor_dichotomy` fixes matching constructors and rejects
mismatching payload arities, with arbitrary concrete payloads.
`raw_fixed_of_compatible_constraints` lifts finite compatibility conditions
to arbitrary fixed points through constructor observation density.

**Counterexample to the unequal-count clause:**
`Polynomial.different_handler_counts_not_div` in
`Hstar/Counterexamples/PolynomialComposition.lean` proves

```text
Polynomial.raw (fun _ : Fin 2 => 1) ∘
Polynomial.raw (fun _ : Fin 1 => 0) ≠ DIV.
```

Here `Fin m` indexes m handler slots. The inner one-slot, zero-payload cast
fixes I. For the outer two-slot, one-payload cast, erasure of I is
`I (K z) (K z) = z` (`identity_valid_two_unary`). Valid inputs have natural
outputs; naturality at a bottom section excludes top
(`Cast.not_top_of_valid`). Thus the composite sends I to a value different
from top, whereas `DIV I = ⊤`.

For total signatures, the replacement is now proved:
`Polynomial.raw_comp_eq_div_iff` checks whether any inner constructor
selects a corresponding outer handler with compatible total arity.
A constructor with all fields BOT witnesses failure of absorption when
a compatible slot exists. See [the exact test](pomagma-rules.md#f-unequal-handler-counts).

This matters for a reducer: unequal handler counts alone do not justify
replacement by DIV. The seven particular proposed shortcuts, including
`SEMI ∘ BOOOL = DIV`, `BOOOL ∘ PROOD = DIV`, and `SUUM ∘ PROOD = DIV`, now
have separate checked proofs in `Pomagma/Rules.lean`; see
[the operational task audit](operational-task-audit.md). The counterexample
continues to refute the generic unequal-count rule. The equal-count meet
rule handles absent or shared slots, with exact signature bridges for
SUUM/MAAYBE in `Pomagma/Rules.lean`.

**C4.6 (stacked closures and intersection).** For closures a and b, `a ∘ b`
is a closure iff `a ∘ b = P a b = V (a ⊔ b)`. **Proved:** `IsClosure.comp_isClosure_iff`. Here `P a b` is defined as
`V (a ⊔ b)` by `Behavior.intersection`, so the two right-hand expressions
are definitionally equal. If `x = a (b x)`, then `x ⊑ b x ⊑ a (b x) = x`, so x lies in both ranges.
Closures are determined by their ranges, and the fixed points of `P a b` are
exactly the common fixed points.

For arrows, `(a → b) ∘ (c → d) = (c ∘ a) → (b ∘ d)` by C4.3. This is a
closure whenever `c ∘ a` and `b ∘ d` are closures, by `IsClosure.arrow`
(already checked in `TypeClosure.lean`). Equal-count polynomial codes
always compose to a closure by the checked C4.5 meet theorem; the proposed
DIV rule for unequal counts is false. Matching typed-payload maps, which are iterated arrows, now commute with
polynomial casts (`Polynomial.Cast.payloadMap_comm`). The general mixed
case remains open. `IsClosure.comp_isClosure_iff_preserves_fixed` gives its
exact semantic criterion: the outer closure preserves the inner closure's
fixed points.

## 5. Type passing through V

Here λβp names the untyped lambda calculus with beta conversion and a
universal-retraction constant p. Pω denotes the powerset domain on the
natural numbers; comparison with that domain is not assumed.

**C5.1 (closure version of λβp).** With p := V: `V V = V`, `V x` is a closure
for every x, and `V x = x` for every closure x. **Proved:** `V V = V`
is `BasicTypes.lean::closure_universe`. `TypeConstruction.isClosure_closure` proves that every `V x` is a closure;
`IsClosure` is defined as `V x = x`, and
`isClosure_of_extensive_idempotent` proves the equivalent extensive,
idempotent interface. These results use the characterization of `V f x` as the least y with `x ⊑ y` and `f y ⊑ y`,
together with the closure properties of V in
[the closure notes](closures.md). The interface is already collected in `TypeClosure.lean`.

**C5.2 (Amadio–Longo soundness with closures).** Define

```text
⟦∀x:A. B⟧ = λz t. (λx. ⟦B⟧) (⟦A⟧ t) (z (⟦A⟧ t))
```

and interpret type variables as closures. Then `Γ ⊢ a : A` implies
`⟦A⟧ ⟦a⟧ = ⟦a⟧` for System F, and for the Calculus of Constructions with
Type:Type. **Open as a typing soundness theorem.** The displayed type constructor
is now a finite SKJ term `Term.dependentArrow`.
`TypeConstruction.IsClosure.dependentArrow` proves that it is a closure
when A is a closure and B is closure-valued on A's fixed points.
`isClosure_forall_closures` specializes this to quantification over V.
`dependentArrow_constant` recovers the hereditary arrow for constant B.

The document has not specified a term translation, environment semantics,
substitution lemma, conversion rule, or typing derivations. Ordinary
uncast lambda erasure cannot satisfy the proposed fixed-point statement:
`IsClosure.arrow_identity_iff` proves that identity is fixed by `a → a`
only when the closure a is itself identity. In particular the usual typed
identity at the DIV domain is an obstruction. A translation inserting
casts at typed abstractions is a possible route; constructor closure alone
does not prove that translation sound.

Berardi (1991, Thm. 1.3.4) states soundness for λβp with retractions, and
Berline (1992, Lemma 5.4d) states closure of the type constructors in
extensional models. Neither substitutes for checking the chosen term
translation here. System F means the polymorphic lambda calculus; the
Calculus of Constructions is the dependent type calculus. Type:Type means
that the universe itself has its own universe type.

**C5.3 (no data correctness).** Under C5.2, the type
`∀α. (α → α) → α → α` has inhabitants that are not Church numerals.
**Proved in the literal numeral-only sense, independently of C5.2:**
`TypeConstruction.ClosureChurch.nonnumeral_inhabitant` in
`Hstar/Counterexamples/ClosureChurchType.lean`. The exact finite cast
`Term.closureChurchType` is `dependentArrow V (λa. (a → a) → a → a)`.
The finite term `Term.closureChurchChoice` casts `λa. zero ⊔ one` into
that type. It is fixed, is neither bottom nor top, and differs from every
ordinary type-passed numeral `λa. numeral n`. At the identity type argument
it returns `x ⊔ h x` on iterator h and seed x (`choice_apply`). A bottom
iterator and top seed separate it from every positive numeral; a top
iterator and bottom seed separate it from zero.

This does **not** distinguish this interpretation from the raw A Church
cast: `ChurchNumeral.Tree.raw_fixes` also fixes joins of numerals, as well
as bottom, top, and other finite Church trees. Thus the earlier suggestion
that this literal counterexample alone explains a data-correctness
advantage of A was too strong. For the raw A cast, exact classification by
observation coverage with partial nondeterministic Church trees is now proved by
`ChurchNumeral.raw_fixed_iff_top_or_finite_joins`, and
`ChurchNumeral.typedOutputCover` proves the Church output-coverage premise.
See [hereditary casts](hereditary-casts.md). General typing soundness and
exact classification of the closure-based type remain separate questions.

**C5.4 (no universal retraction).** No closed SKJ term p satisfies
`p p = p`, `p x ∘ p x = p x` for all x, and `p x = x` for every idempotent x.
**Open in the concrete observation semantics.** The exact target is
nonexistence of a behavior p with
`app p p = p`,
`∀ x, Algebra.comp (app p x) (app p x) = app p x`, and
`∀ x, Algebra.comp x x = x → app p x = x`.
Every behavior has a finite SKJ representative (`Behavior.exists_term`),
so this target has the same quantifier scope as the closed-term claim.

Ershov's obstruction in the powerset model Pω does not transfer without a
model-comparison theorem. The project has not identified its contextual
quotient with Pω or another specified domain model. Likewise, failure of
Berardi's stable construction to apply to nondeterministic join is not a
nonexistence proof. A direct observational obstruction, or a suitable
model-transfer theorem, is still needed. This conjecture is not used by
any of the checked reduction laws above.

## 6. Orthogonality

**C6.1 (ranges of closures as biorthogonals).** For each closure t, its range
is closed under the biorthogonal of convergence tests:
`range t = (range t)⊥⊥`, where `x ⊥ c` means that context c applied to x
diverges. **Incorrect for the specified divergence polarity.**
`Behavior.divergenceBiorthogonal` formalizes exactly the displayed
polarity, taking divergence to mean that the context's resulting behavior
is bottom. It is downward closed (`divergenceBiorthogonal_lower`). Every
closure fixes top. If a context diverges on top, monotonicity makes it
diverge on every value. Consequently the divergence biorthogonal of
*every* closure range is the entire behavior space
(`IsClosure.range_divergenceBiorthogonal`).

The proposed equality holds exactly for the identity closure
(`IsClosure.range_eq_divergenceBiorthogonal_iff`). The finite definable
closure TOP is an explicit counterexample: its range is `{⊤}` but its
biorthogonal also contains bottom
(`top_range_not_divergenceBiorthogonal`). These theorems are in
`Hstar/Counterexamples/DivergenceBiorthogonal.lean`, in namespace `Hstar.TypeConstruction`
unless prefixed with `Behavior`. Convergence polarity, other test
relations, and Pitts's or Girard's constructions would require separate
statements; the cited analogies do not establish this divergence claim.

## References

- Amal Ahmed, Robert Bruce Findler, Jeremy Siek, Philip Wadler (2011).
  "Blame for all". POPL.
- Stefano Berardi (1991). "Retractions on dI-domains as a model for
  Type:Type". Information and Computation 94.
- Chantal Berline (1992). "Rétractions et interprétation interne du
  polymorphisme". RAIRO Theor. Inform. Appl. 26(1).
- Vincent Danos, Laurent Regnier (1993). "Local and asynchronous
  beta-reduction". LICS.
- Robert Bruce Findler, Matthias Blume (2006). "Contracts as pairs of
  projections". FLOPS.
- Jean-Yves Girard (1995). "On geometry of interaction". Proof and
  Computation.
- Fritz Henglein (1994). "Dynamic typing: syntax and proof theory". Science
  of Computer Programming 22(3).
- Georg Neis, Derek Dreyer, Andreas Rossberg (2011). "Non-parametric
  parametricity". JFP 21(4–5).
- Maurice Nivat, Jean-François Perrot (1970). "Une généralisation du monoïde
  bicyclique". C. R. Acad. Sci. Paris.
- Andrew Pitts (2000). "Parametric polymorphism and operational
  equivalence". MSCS 10.
- Jeremy Siek, Philip Wadler (2010). "Threesomes, with and without blame".
  POPL.
- Satish Thatte (1990). "Quasi-static typing". POPL.

## Review commands

```sh
lake build Hstar.A.Reduction Hstar.CastComposition Hstar.Counterexamples.AUpperRewriting Hstar.Counterexamples.DivergenceBiorthogonal
lake test
lake env leanchecker Hstar.A.Reduction
lake env leanchecker Hstar.CastComposition
lake env leanchecker Hstar.Counterexamples.AUpperRewriting
lake env leanchecker Hstar.Counterexamples.DivergenceBiorthogonal
```

The full test suite, ordinary replay, and fresh replay (`leanchecker --fresh`)
passed for the four first-checkpoint modules above.
`Test/Headlines.lean` pins the principal statements and their axiom lists:
only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` occur.
The nonconfluence theorem also has those standard dependencies.
Kernel replay uses Lean's kernel, not an implementation-independent verifier.

Second-checkpoint modules:

```sh
lake build Hstar.Counterexamples.AReductionProbes Hstar.DependentTypeClosure Hstar.Counterexamples.ClosureChurchType Hstar.Polynomial.Composition
lake env leanchecker Hstar.Counterexamples.AReductionProbes
lake env leanchecker Hstar.DependentTypeClosure
lake env leanchecker Hstar.Counterexamples.ClosureChurchType
lake env leanchecker Hstar.Polynomial.Composition
```

The full test suite, ordinary replay, and fresh replay passed for these
four modules (fresh replay of `ClosureChurchType` also rechecks
`DependentTypeClosure`).
Their principal statements and standard-axiom dependencies are pinned in
`Test/Headlines.lean` too.

Third-checkpoint modules:

```sh
lake build Hstar.PartialPolynomialTypes Hstar.Counterexamples.PolynomialComposition
lake env leanchecker Hstar.PartialPolynomialTypes
lake env leanchecker --fresh Hstar.PartialPolynomialTypes
lake env leanchecker Hstar.Counterexamples.PolynomialComposition
lake env leanchecker --fresh Hstar.Counterexamples.PolynomialComposition
```

The full build, `lake test`, ordinary replay, and fresh replay passed for
this checkpoint. The meet, all-absent DIV, and unequal-count counterexample
statements and their axiom lists are pinned in `Test/Headlines.lean`.
No added calculus axioms or placeholder proofs are used. Fresh replay of
the first and second checkpoint modules also passed; each ordinary replay
command above can be rerun with `--fresh` to include all imported declarations.

Fourth checkpoint: `Hstar.A.Join` and its continuity helper
`Hstar.JoinContinuity`. The full build, `lake test`, ordinary replay of
`Hstar.A.Join`, and fresh replay of `Hstar.A.Join` all passed. Fresh replay
includes the imported continuity helper and the A implementation.
The four new headline statements and their axiom audits are pinned in
`Test/Headlines.lean`; each uses only `propext`, `Classical.choice`, and
`Quot.sound`. No added axioms or placeholder proofs are used. These checks
use Lean's kernel, including fresh replay of imported declarations.
