# Operational A task audit

This records the tasks supplied in `doc/todo.md` on 2026-11-07. All
statements concern the concrete contextual H* quotient. Every behavior has
a finite SKJ representative; application on arbitrary completed elements
is not assumed. `ABIND r s. M` means `A (λr s. M)`, with one shared pair
satisfying `r ∘ s ≤ I`. V uses the corrected recursion in Pomagma's
`closures.theory`.

## Reducer soundness

**T1.1: all seven proposed shortcuts are proved.** In `Hstar.Pomagma.Rules`:

| Equation | Theorem |
| --- | --- |
| SEMI ∘ BOOOL = DIV | `semi_comp_boool` |
| BOOOL ∘ SEMI = DIV | `boool_comp_semi` |
| MAAYBE ∘ SEMI = DIV | `maaybe_comp_semi` |
| SEMI ∘ MAAYBE = DIV | `semi_comp_maaybe` |
| BOOOL ∘ PROOD = DIV | `boool_comp_prood` |
| MAAYBE ∘ PROOD = DIV | `maaybe_comp_prood` |
| SUUM ∘ PROOD = DIV | `suum_comp_prood` |

These are pointwise equalities on arbitrary inputs, not just tests on
finite constructor examples. The reusable theorem
`Polynomial.Cast.comp_eq_div_of_rejects_constructors` says that a strict,
TOP-preserving function which rejects every constructor absorbs the raw
cast to DIV. Constructor coverage reduces arbitrary valid sources to
finite constructor joins; invalid sources already give TOP.

For an inner one-handler constructor with n fields, validity at a
*two*-handler signature forces its first handler's arity to be n + 1
(`valid_one_handler_at_two_handlers`). This excludes the five relevant
one-handler to two-handler compositions. In the opposite direction,
`two_handler_constructor_not_le_identity` handles signatures whose first
handler is nullary, with no restriction on the second handler's arity.

The generic unequal-count rule remains false
(`different_handler_counts_not_div`). These seven equations do not restore
it. Installing checked rules in Pomagma's sibling reducer is separate
work, outside this repository task.

**T1.2: the generic erasure obligation is proved.** For every finite
signature, every `cast : Polynomial.Cast arity`, and every input f,

```text
SEMI (erase arity f) BOT ≤ cast.raw f
cast.raw f = cast.raw f ⊔ SEMI (erase arity f) BOT.
```

The exact names are `Cast.erasure_obligation_le` and
`Cast.sup_erasure_obligation` in `Polynomial/Erasure.lean`. Valid inputs
have erasure below I, so the error obligation is BOT; invalid inputs cast
to TOP. The empty signature is included. These equations use
`semiCandidate`, already proved equal to raw SEMI.

**T1.3 is proved for arbitrary program payloads.** The finite-tree
interface is `Cast.repairTerm_spec`. The more general
`Cast.repairHead_spec` takes a closed variable-headed normal form
`p : HeadProgram n` with arbitrary finite program syntax in every
argument slot. Those programs may diverge or have infinite behavior.
`HeadProgram.forSignature` adds enough eta arguments to expose all
handlers, preserving the denotation. `repairProgramHead` reads the
handler tag and substitutes TOP for the handler and answer variables
in the payload programs. It produces a finite SKJ term.

For every `cast : Polynomial.Cast arity` and x equal to the denotation
of the source normal form, the result is

```text
cast.raw x = denote (repairProgramHead arity (p.forSignature m)) ⊔ SEMI (erase arity x) BOT.
```

The proof inverts the erased answer spine for arbitrary programs. The
upper bound uses the forwarded fields and monotonicity. The lower bound
keeps one exact section through all payloads. If the input is invalid,
the erasure obligation raises the entire result to TOP. The statement
includes empty signatures.

**Raw closure criteria.** In `Hstar.TypeConstruction`,
`isClosure_aBind_of_instance_absorption` applies when one admissible
callback instance bounds I, every admissible instance preserves binary
joins, and each mixed composite is below another admissible instance.
`isClosure_aBind_of_mixed_absorption` also accepts a direct bound of the
mixed composites by `A g`. The criterion
`isClosure_aBind_of_directed_closures` uses a directed family of closure
instances and needs no join-preservation premise. Its proof retains one
instance through all demands in a duplicated context.
`Examples.badGenerator_no_extensive_instance` identifies the failed
extensivity premise for the existing constant-K counterexample.

The repair and closure criteria can be replayed with

```sh
lake build
lake env leanchecker --fresh Hstar.Polynomial.HeadRepair
lake env leanchecker --fresh Hstar.A.ClosureCriteria
lake build Headlines
```

## Moving and eliminating binders

**T2.1: a sound sufficient syntax criterion is proved.**
`Archive/JoinContexts.lean` defines `JoinContext α` with exactly one distinguished
hole. Its constructors allow function-position application to a fixed
expression, joins with a fixed expression on either side, lambda
abstraction, and application of a certified `JoinOperator` to the hole
context. Certified operators include I, BOT, TOP, K, W, and every finite
polynomial signature. The fixed expressions contain no hole.

`JoinContext.compile` is existing SKJ expression syntax, including verified
bracket abstraction for lambda. `eval_sup` proves binary join preservation
in every environment. `JoinContext.aBind_comm` proves
`C[A f] = A (λr s. C[f r s])`, with the callback supplied by its exact
application equations. This is a sufficient criterion, not a classification
of all join-preserving contexts. It makes no claim that beta reduction
preserves the literal one-hole syntax; the compiled semantic contract does
hold after semantics-preserving reductions.

**T2.2: independent binders commute.** `Behavior.aBind_comm` in
`Archive/ABinderAudit.lean` takes a four-argument body m, its argument-swapped body
n, and outer callbacks f and g. The hypotheses are exactly:

```text
f r s = A (m r s)
g t u = A (n t u)
m r s t u = n t u r s.
```

It proves `A f = A g` by interchanging the two universal upper-bound
contracts. No join preservation in an argument position is assumed. Each
pair remains shared throughout its own body.

**T2.3: unrestricted coherent rejection is refuted.**
`coherent_rejection_counterexample` gives the two errors `r TOP` and
`s BOT`. The admissible pair `(DIV,BOT)` raises the first to TOP; the
admissible pair `(BOT,TOP)` raises the second to TOP. If one admissible
pair raised both, then

```text
BOT ≥ r (s BOT) = r TOP = TOP,
```

which is impossible. Closure of admissible pairs under composition does
not preserve arbitrary rejection observations. The theorem refutes the
stated unrestricted two-error claim, not any additional restricted class
of errors from the dissertation's Simple construction.

**T2.4: the restricted indexed word system is proved terminating and
confluent.** `Archive/AIndexedRewriting.lean` specifies precisely:

```text
R_i (S_i w) → w
R_i (S_j w) → TOP        when i ≠ j
R_i TOP → TOP
S_i TOP → TOP
```

Rules apply under R and S contexts. `terminating` uses strict word-length
decrease. `normalize_reachable`, `Step.normalize_eq`, and `confluent`
supply a common canonical reduct. `normalize_normal` and
`normal_iff_irreducible` classify normal forms as TOP or sections followed
by retractions of the input. `Step.sound` proves the upper-bound direction
for every indexed family of admissible pairs. Mismatched weakening and
TOP propagation are upper bounds, not equations for a fixed pair.

The unrestricted rule `S_i w → TOP` is deliberately absent. Adding it
recovers the old cancellation fork and destroys confluence, as proved in
`Counterexamples/AUpperRewriting.lean`. This restriction is essential.

**T2.5: a recognizable beta-stable sufficient fusion criterion is
proved.** In `Archive/AFusionSyntax.lean`, `Fused r s t` certifies that the two
specified free variables occur only as sandwiches `r (s body)`. Ordinary
variables, applications, joins, lambda and kappa are otherwise unrestricted;
a sandwich body may contain more sandwiches. `check` is a total computable
recognizer, and `check_iff` proves its exact acceptance and rejection
contract on every raw lambda-kappa term.

`Fused.subst` permits copying certified arguments. `BetaStep` is ordinary
capture-avoiding beta reduction closed under all syntax constructors;
`BetaStep.denote_eq` connects it to the existing verified compiler.
`BetaStep.preserves_fused` proves that every such step preserves the
literal grammar, including steps that duplicate variables. This is
stronger than merely preserving the denotation of an initially fused term.

`Fused.factor` proves dependence on r and s only through `r ∘ s`.
For a closed two-variable body t, `bodyTerm t` compiles its binder callback;
`functionTerm t` replaces r by a fresh composite parameter and s by I,
then abstracts that parameter. `Fused.aBind_fusion` proves exactly

```text
A (bodyTerm t) = functionTerm t I.
```

The compiled function has no free r or s. This settles the request for a
sufficient stable syntax criterion; it is not a classification of semantic
fusion, nor a proof that Danos–Regnier well-splitness is beta stable.

## Closure leaves and recursion

**T3.1: typed payload maps commute and give closures.**
`Polynomial/Payloads.lean` supplies the explicit finite implementations
`payloadActionTerm` and `payloadMapTerm`. A payload action is an iterated
hereditary arrow, ending at I:

```text
action [c₁,…,cₙ] f x₁ … xₙ = f (c₁ x₁) … (cₙ xₙ).
```

For each handler slot i, give a list `cs i` with length `arity i`. The
outer payload map precomposes each handler with its payload action.
`denote_payloadMapTerm` identifies the finite syntax exactly with this
semantic construction. `Cast.payloadMap_comm` proves

```text
cast.raw ∘ payloadMap cs = payloadMap cs ∘ cast.raw.
```

This equation holds even for arbitrary payload functions. If every field
function is a closure, `payloadMap_isClosure` and
`Cast.payloadMap_comp_isClosure` prove that both the map and its composite
with the raw cast are closures. The proof commutes answer
postcomposition with field precomposition; it does not distribute an
arbitrary retraction over a join. These results include signatures with
zero handlers or zero payloads. By `IsClosure.comp_isClosure_iff`, the
composite also equals `P cast.raw (payloadMap cs)`.

**T3.2: the Scott recursive cast unfolds without V.**
`Archive/ScottNumeralClosure.lean` defines the finite terms
`Term.scottNumeralStep` and `Term.scottNumeralCast`. The step is exactly
`λt. MAAYBE ∘ map(t)`, where only SOME's one payload is mapped. In namespace
`TypeConstruction.ScottNumeral`, `step_preserves_closures` uses T3.1,
`cast_isClosure` proves closure, and `cast_unfold` proves

```text
cast = MAAYBE ∘ map(cast).
```

The motivating typed-payload claim was compared with Obermeyer (2009,
Lemma 3.6.25); the proof here uses the corrected V/P definitions.

The definition is `μ_V step = Y (V ∘ step)`; closure preservation removes
V from unfolding. No identification with the separately defined `nuumCast`
is claimed.

**T3.3: the displayed unrestricted recursion-placement equation is
refuted.** Take the body `M[a] = a`, independent of both bound pair fields.
By `aBind_constant`, the proposed equation reduces to `Y I = V I I`.
`raw_recursion_inside_closure_counterexample` proves that the left side is
BOT and the right side is I, with a checked inequality between them. A
restricted guarded equation would require a new statement and explicit
hypotheses; it does not follow from the displayed identity.

**T3.4 is proved.**
`ChurchNumeral.typedOutputCover` gives the typed output-cover premise for
Church numerals and `Hereditary.typedOutputCover` for every one-atom code.
`Hereditary.prenexRaw_isClosure` and `Hereditary.prenexTypedOutputCover`
prove closure and typed output coverage for prenex casts over any finite
number of atoms. See [hereditary-casts.md](hereditary-casts.md#prenex-binding).

## Remaining composition and typing tasks

T4.1 asks for mixed arrow/polynomial and recursive composition criteria.
`IsClosure.comp_isClosure_iff_preserves_fixed` now gives an exact semantic
reduction for any closures a and b: `a ∘ b` is a closure precisely when a
maps every fixed point of b to another fixed point of b. This supplies a
specific obligation for mixed or recursive codes, not an executable
decision procedure for them.
T3.1 supplies a mixed subclass: payload maps are iterated arrows and
commute with the matching polynomial cast. General arrows and μ codes
are not decided by that result.

T4.2 still needs a specified cast-inserting System F translation, its
substitution and environment contracts, and induction over typing.
Uncast erasure is already refuted by `IsClosure.arrow_identity_iff`.
T4.3, nonexistence of a universal retraction, remains open in this quotient;
model-specific nonexistence theorems have not been transferred here.

## Review

The principal statements and axiom lists are pinned in
`Test/Headlines.lean` by `scripts/headlines.py`. Reproduction commands:

```sh
lake build
lake test
lake env leanchecker --fresh Hstar.Pomagma.Rules
lake env leanchecker --fresh Hstar.Archive.AFusionSyntax
lake env leanchecker --fresh Hstar.Archive.ABinderAudit
lake env leanchecker --fresh Hstar.Archive.AIndexedRewriting
lake env leanchecker --fresh Hstar.Archive.JoinContexts
lake env leanchecker --fresh Hstar.Archive.ScottNumeralClosure
```

Fresh replay of the last module includes the generic payload-map
construction. Replay uses Lean's kernel, not an implementation-independent
verifier. The executed checks and their outcomes are recorded with the
validated milestone in [proof-plan.md](proof-plan.md).
