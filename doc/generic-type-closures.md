# Generic A-generated closures and a finite type-code grammar

The named raw types now belong to an infinite proved family. For every
finite Church constructor signature, there is an explicit finite generator g
such that `V (A g) = A g`. These casts also preserve binary joins.
A separate syntax theorem closes this family under hereditary arrows,
certified atomic closures, and recursion within closures.

## Conventions and exact scope

Application associates left. `I x = x` is identity, `K x y = x` is the
constant-function combinator, `x ⊔ y` is binary join, and `x ⊑ y` is
observational order. Bottom and top are `⊥` and `⊤`. Composition is
`(r ∘ s) x = r (s x)`. A pair `(r,s)` is admissible when `r ∘ s ⊑ I`.
The verified type constructor A aggregates all admissible Church pairs;
see [its characterizations](a-characterizations.md).

V is the corrected least-closure operator. A behavior t is a closure when
`V t = t`, equivalently `I ⊑ t` and `t ∘ t = t`. `IsClosure` abbreviates
that equation in `Hstar.TypeConstruction`. Equality throughout is concrete
contextual observational equality. Every implementation below is finite
syntax built from S, K, J, and application, abbreviated SKJ; these
combinators implement substitution, constant functions, and binary join.

## All finite Church polynomial signatures

A signature consists of a natural number m and a function
`arity : Fin m → Nat`. Here `Fin m` indexes the m constructors, and `arity i`
counts the payload fields accepted by constructor i. The payloads are
arbitrary untyped behaviors. A handler is the function supplied for one
constructor.

For a section s, let `post n s h` be the n-argument postcomposition

```text
post n s h x₁ ... xₙ = s (h x₁ ... xₙ).
```

The finite generator transports every handler through that same s and
retracts the result with r:

```text
g r s f h_(m-1) ... h_0 =
  r (f (post (arity (m-1)) s h_(m-1)) ... (post (arity 0) s h_0)).
```

The scope and handler order are formalized by `Polynomial.generator_apply`.
The actual finite term is `Polynomial.generator arity`; its raw A
application is `Polynomial.rawTerm arity`, with concrete behavior
`Polynomial.raw arity`. The namespace prefix is `Hstar.Polynomial`.

The checked results, with no signature-specific hypotheses, are:

```text
Polynomial.raw_closure       : V (Polynomial.raw arity) = Polynomial.raw arity
Polynomial.raw_extensive     : f ⊑ Polynomial.raw arity f
Polynomial.raw_idempotent    : Polynomial.raw arity (Polynomial.raw arity f)
                                = Polynomial.raw arity f
Polynomial.raw_preservesJoin : Polynomial.raw arity (f ⊔ h)
                                = Polynomial.raw arity f ⊔ Polynomial.raw arity h.
```

These displays use mathematical notation for the Lean statements. The
family includes any finite number of constructors and any finite payload
arity, including no constructors. For example, the signature `[0,2,3]`
describes nullary, binary-payload, and ternary-payload constructors.

### The named types are exact instances

Signature lists below are in reverse handler-application order. These are
equalities with the previous raw types, not merely new closures with similar
inhabitants. The bridge theorems are in `Hstar.TypeConstruction.Examples`.

| Existing type | Signature | Exact bridge theorem |
| --- | --- | --- |
| DIV | `[]` | `polynomial_div` |
| SEMI | `[0]` | `polynomial_semi` |
| BOOOL | `[0,0]` | `polynomial_boool` |
| BOOX | `[1]` | `polynomial_boox` |
| MAAYBE | `[1,0]` | `polynomial_maaybe` |
| SUUM | `[1,1]` | `polynomial_suum` |
| PROOD | `[2]` | `polynomial_prood` |

The one-constructor signatures `[0]`, `[1]`, and `[2]` are the zero-,
one-, and two-field tuple types SEMI, BOOX, and PROOD. BOX and PROD add
disambiguation; see [the tuple family](tuple-types.md).

### The uniform rejection argument

The previous `Polynomial.Cast` interface states the exact transport
equation and the A supremum rule through head contexts. The existing finite
rounding theorem proves closure provided invalid sources are raised to top.
`PolynomialErasure.lean` discharges that premise for every signature.

Erase a source f by giving each handler the same answer z, wrapped in as
many constant-function binders as its payload arity. The finite erasure
program obeys the conjugation equation

```text
erase (transport r s f) = r ∘ erase f ∘ s.
```

An input is valid exactly when `erase f ⊑ I`. Otherwise SEMI raises its
erasure to top, and monotonicity transfers this to the raw cast's erasure.
Erasure reflects top: setting z to bottom makes all handlers bottom, so an
erased top result forces the source itself to be top. This gives
`Polynomial.Cast.rejects_invalid` uniformly, including the empty signature.
The stronger exact equation `Polynomial.Cast.erase_raw` is
`erase (cast.raw f) = SEMI (erase f)`, without a validity premise. Its
lower bound is `Cast.semi_erase_le_erase_raw`; the reverse bound applies
the head supremum law and bounds every erased admissible transport by SEMI.
This gives an equational rejection rule for a macro compiler. The named
MAAYBE, SUUM, PROOD, BOOX, and BOOOL equations are recorded in
[the reduction audit, C3.4](a-reduction-conjectures.md#3-rejection).

Erasure also reflects bottom on **all** concrete sources
(`Polynomial.erase_reflect_bot`): at z = TOP all constant handlers are
TOP, and a finite stack of TOP arguments reflects bottom. Combining both
reflection laws with SEMI's range yields `Cast.erase_trichotomy`:
the cast output is TOP, is BOT, or erases to I. This does not restrict its
payloads to finite values.

The rounding theorem then gives closure, idempotence, and join preservation.
Its finite-observation argument does not assume that arbitrary retractions
preserve joins in their arguments.

This is also a structural criterion for an existing cast: implementing the
two `Polynomial.Cast` contracts is enough. `Polynomial.Cast.raw_eq` identifies
every such cast with the explicit uniform generator of the same signature.
The canonical `Polynomial.generator` construction supplies these contracts
for every signature, rather than assuming them for an arbitrary callback.

## Hereditary arrows and atomic closures

Define `s → t = λf x. t (f (s x))`. The theorem
`IsClosure.arrow` proves that it is a closure whenever s and t are closures.
Its finite implementation is `Term.typeArrow`. Extensivity follows from
the extensivity of both operands; idempotence cancels two uses each of s
and t. No join-preservation assumption on the operands is needed.

Any finite term already proved to be a closure can be an atomic type.
This is an explicit premise, not a decision procedure for arbitrary
closure terms.

## Recursive types within closures

Raw behavior recursion cannot be used without a restriction: `Y I = ⊥`,
so the raw interpretation of `μx.x` is not a closure. Here Y denotes the
verified operational least-fixed-point combinator, and μ denotes a recursive
binder. Following the closure-valued interpretation, define

```text
μ_V F = Y (V ∘ F).
```

Its finite implementation is `Term.closureFixedPoint`; its behavior is
`TypeConstruction.closedFixedPoint F`. It satisfies:

```text
V (μ_V F) = μ_V F
μ_V F = V (F (μ_V F))
V c = c  and  F c ⊑ c  ⇒  μ_V F ⊑ c.
```

Thus it is the least closure prefixed point of F, where prefixed means
`F c ⊑ c`. If F maps closures to closures, the V in the unfolding is
redundant and `μ_V F = F (μ_V F)`. This is
`closedFixedPoint_unfold_of_preserves`. In particular `μ_V I = I`, so
`μx.x` is interpreted as the least closure, rather than bottom. The
minimality theorem uses operational fixed-point leastness; no application
on arbitrary completed elements is assumed.

## The checked type-code grammar

`Hstar.TypeConstruction.Code n` has n free recursive variables and grammar

```text
T ::= X_i | atom_i | T → T | Poly[n₀,...,nₖ] | μ_V X. T.
```

Here `X_i` is one of the n variables, `atom_i` names a term in a supplied
family of certified atomic closures, and `Poly[...]` is the polynomial A
binding defined above. The recursive binder adds one variable, with index
zero innermost. `Code.compile` produces a scoped SKJ expression;
`Code.closedTerm` produces a finite closed term from a code with no free
variables. `Code.denote_closedTerm` is its exact interpretation equation.

`Code.denotes_closure` proves every code denotes a closure whenever its
atomic terms and free variables are closures. `Code.closedTerm_isClosure`
specializes this to the compiled finite closed terms. `Code.denote_mu_unfold`
proves ordinary unfolding for every recursive code, because the body's
closure-preservation follows from the same structural theorem.

For a fixed computable family of certified atomic terms, this grammar gives
an enumerable class and a finite syntax-directed compiler. It does not
require deciding whether arbitrary terms are closures. Checked examples
include a `[0,2,3]` polynomial type and the recursive arrow type
`μ_V X. X → Poly[2]`, including its exact unfolding equation.
The compiler is a verified Lean function producing finite terms for each
code; no universal SKJ interpreter for type codes is claimed.

## Boundary: general binding still needs a variance-sensitive argument

This proves arbitrary polynomial binding and closure under the outer type
constructions above. It does not yet prove that `A (λr s. code r s)` is a
closure for every mixed-variance arrow code. For example, the usual Church
numeral code binds a variable inside a handler's payload domain; this is
outside the untyped-payload polynomial signature. The dissertation's §3.6
paired negative/positive interpretation describes that broader target, but
its original Simple constructor includes an outer V. Removing that V for
the present A still requires a proof for the broader codes.

There is now a checked hereditary-code soundness theorem: every finite
simply typed lambda-join term is fixed by its raw A cast. The Church case
also covers a nonbottom infinite value. [Hereditary cast notes](hereditary-casts.md)
state these results and the still-open typed-output coverage premise needed
for raw closure.

No theorem can cover arbitrary callbacks g: the finite constant callback
`g r s = K` gives `A g = K`, and K is not a closure. The checked example is
`a_badGenerator_not_closure`. The next mathematical obligation for broader
binding is therefore to state and prove an appropriate variance-sensitive
code interpretation, rather than assume unrestricted A application.

## Review commands

```sh
lake build Hstar.TypeConstructionExamples
lake build
lake env leanchecker Hstar.ClosureTypeCodes
lake env leanchecker Hstar.TypeConstructionExamples
lake env leanchecker --fresh Hstar.ClosureTypeCodes
lake env leanchecker --fresh Hstar.TypeConstructionExamples
lake env lean --stdin <<'LEAN'
import Hstar.TypeConstructionExamples
#print axioms Hstar.Polynomial.raw_closure
#print axioms Hstar.Polynomial.raw_preservesJoin
#print axioms Hstar.TypeConstruction.IsClosure.arrow
#print axioms Hstar.TypeConstruction.Code.closedTerm_isClosure
#print axioms Hstar.TypeConstruction.Code.denote_mu_unfold
#print axioms Hstar.TypeConstruction.Examples.a_badGenerator_not_closure
LEAN
```

Replay uses Lean's kernel. The axioms used are Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`, or a subset for the purely algebraic
closure-construction lemmas.

Verification at this milestone: full `lake build` passed (923 jobs), as did
ordinary and fresh replay of `Hstar.ClosureTypeCodes` and
`Hstar.TypeConstructionExamples`. The displayed axiom audits report only
the standard axioms above. Warnings remain errors; no placeholder proofs
or calculus axioms were added. Local documentation links and section
anchors were checked as well.
