# Zero-, one-, and two-field tuple types

SEMI, BOOX, and PROOD are the raw tuple types with zero, one, and two
payload fields. BOX and PROD are the disambiguated one- and two-field
types. Their payloads are arbitrary untyped behaviors. The same distinction
at zero fields gives UNIT, whose nonerror inhabitant is the empty tuple.

| | Zero fields | One field | Two fields |
| --- | --- | --- | --- |
| Raw choices of tuples | SEMI | BOOX | PROOD |
| Disambiguated tuples | UNIT | BOX | PROD |

## Notation and encoding

A behavior is a closed program modulo contextual observational equality:
two programs agree when every program context agrees on whether they have
a head normal form. Application associates left. Write `x ⊑ y` for
observational order, `x ⊔ y` for binary join, `BOT` for bottom (no successful
observation), and `TOP` for top (the error behavior). A join represents
nondeterministic alternatives. It is already idempotent: `x ⊔ x = x`.

The combinators used here obey `I x = x`, `K x y = x`, `F x y = y`,
`J x y = x ⊔ y`, and `C f x y = f y x`; thus `F = K I` and `CI = C I`.
Composition is `(r ∘ s) x = r (s x)`. A Church tuple passes its fields to
one handler, meaning a function supplied by the consumer:

| Number of fields | Tuple constructor | Handler equation | Raw type signature | Disambiguated type |
| --- | --- | --- | --- | --- |
| 0 | `I = λf. f` | `I f = f` | SEMI: `[0]` | UNIT |
| 1 | `CI x = λf. f x` | `(CI x) f = f x` | BOOX: `[1]` | BOX |
| 2 | `PAIR x y = λf. f x y` | `(PAIR x y) f = f x y` | PROOD: `[2]` | PROD |

Each signature `[n]` means **one constructor with n fields**. In particular,
`[0]` is different from the empty signature `[]`, which has no constructor
and gives DIV. SEMI has exactly the fixed points BOT, I, and TOP: BOT is
the empty choice of tuples, while I is the zero-field tuple itself.

V is the least-closure operator. A type t is a closure when `V t = t`,
equivalently `I ⊑ t` and `t ∘ t = t`. Its inhabitants are the fixed points
`t x = x`. Type intersection is the corrected `P a d = V (a ⊔ d)`.
The type constructor A aggregates the Church pairs of a retraction r and
a section s satisfying `r ∘ s ⊑ I`; see [A characterizations](a-characterizations.md).

## BOOX: choices of one-field tuples

BOOX is the exact polynomial cast `Polynomial.raw (fun _ : Fin 1 => 1)`.
Here `Fin 1` is the one-element constructor index set. Its finite definition
in [Boox.lean](../Hstar/Boox.lean) has the source transport equation

```text
G r s e f = r (e (s ∘ f))
BOOX = A G.
```

This is the polymorphic Church shape `∀a. (any → a) → a`, where `a` is
the abstract handler-answer type and `any` is the identity type I, imposing
no restriction on the payload. The generic polynomial proof establishes
closure and preservation of binary joins for this exact raw expression;
no outer V is needed. It fixes BOT, TOP, every `CI x`, and every finite
join of boxes. Arbitrary valid outputs admit the finite constructor-join
observation covers used by the generic proof; this description does not
assert application to arbitrary elements of the completed observation order.

Erasure tests a source e with constant handlers. It is valid precisely when
`e (K z) ⊑ z` for every behavior z, equivalently `e ∘ K ⊑ I`. Failure gives
`BOOX e = TOP`. The source states this as the unconditional disjunction
`e ∘ K ⊑ I` or `BOOX e = TOP`, proved by `rawBoox_valid_or_top`.
Payload TOP remains valid: `CI TOP` is a box containing
an error, and is fixed by both casts.

Crucially, a choice of boxes need not equal a box containing a choice:

```text
CI x ⊔ CI y ⊑ CI (x ⊔ y),
CI K ⊔ CI F ≠ CI J,              K ⊔ F = J.
```

For the second statement, the callback `h x = x (x BOT TOP) BOT` returns
BOT on K and F, and TOP on J. This is the checked theorem `box_join_ne`.
Arbitrary callbacks need not preserve joins in their arguments, so there
is no general rule distributing `f (x ⊔ y)` into `f x ⊔ f y`.

## BOX: disambiguation by payload reconstruction

The exact finite definition in [Box.lean](../Hstar/Box.lean) is

```text
D e = CI (e I)
BOX = P BOOX D.
```

Its fixed points are exactly TOP and the individual boxes `CI x`. The
following equations and range statement are checked on all inputs:

```text
BOX (CI x) = CI x
BOX TOP = TOP
BOX BOT = CI BOT
BOX (CI x ⊔ CI y) = CI (x ⊔ y)
BOX e = TOP  or  BOX e = CI ((BOX e) I).
```

Disambiguation merges the outer alternatives into the payload of one tuple;
it does not remove nondeterminism inside that payload. BOX raises the empty
choice BOT to an actual box containing BOT. Its reconstruction reads the
payload **after casting**, because casting can enlarge the input. The range
proof adapts the reviewed sibling `tmp/boox-review/BooxReview.lean`: induction
on finite constructor joins bounds a valid raw output by reconstruction,
and the P constraint supplies the reverse inequality. Invalid raw inputs
are raised to TOP. No premise is left open in the BOX classification.

For arbitrary definable functions f and g, comparison after BOX is exactly
comparison on TOP and every single box:

```text
f ∘ BOX ⊑ g ∘ BOX  iff
  f TOP ⊑ g TOP  and  ∀x, f (CI x) ⊑ g (CI x).
```

Neither function needs to preserve joins. Testing only single boxes does
not supply the analogous rule for BOOX's additional choices of boxes.

## The same distinction at two and zero fields

PROOD retains a choice of pairs; PROD disambiguates by extracting both
fields and reconstructing one pair:

```text
PROD (PAIR a b ⊔ PAIR c d) = PAIR (a ⊔ c) (b ⊔ d)
PROD BOT = PAIR BOT BOT.
```

Merging can lose correlations between pair fields. The checked product
example distinguishes a choice of `(K,K)` and `(F,F)` from the pair of the
joined fields. For boxes there is only one field, but the callback example
above still distinguishes the two placements of choice. Both BOX and PROD
fail to preserve binary joins, although BOOX and PROOD preserve them.

At zero fields there is only one nonerror tuple, I, so joining two tuples
already gives I. SEMI retains the empty choice BOT; UNIT raises it to I.
UNIT's exact fixed points are I and TOP. This supplies the zero-field
counterpart of BOX and PROD without an additional tuple constructor.

## Checked entry points and review

Import `Hstar.BasicTypes` for the casts and `Hstar.TypeExamples` for the
counterexamples. Unless qualified, names are in `Hstar.Observation.Behavior`:

| Result | Lean theorem |
| --- | --- |
| One-field constructor and extraction | `box_apply`, `box_identity` |
| Exact polynomial and source transport | `rawBoox_eq_polynomial`, `booxTransport_apply` |
| BOOX closure and joins | `closure_rawBoox`, `rawBoox_preservesJoin` |
| BOOX erasure and rejection | `boox_valid_iff`, `rawBoox_reject`, `rawBoox_valid_or_top` |
| BOX finite definition and closure | `boxCast_eq_intersection`, `closure_boxCast` |
| BOX merging and empty choice | `boxCast_box_join`, `boxCast_bot` |
| Exact BOX inhabitants and range | `boxCast_fixed_iff`, `boxCast_range` |
| BOX comparison | `boxCast_comp_le_iff` |
| Distinguishable choices | `box_join_ne`, `boxCast_not_preservesJoin` |
| Zero- and two-field bridges | `Hstar.TypeConstruction.Examples.polynomial_semi`, `Hstar.TypeConstruction.Examples.polynomial_prood` |

All implementations are finite terms built from the substitution combinator S,
constant-function combinator K, join combinator J, and application (SKJ).
Equalities concern definable behaviors in contextual H* observation semantics.
The sibling repository is a specification reference, not a build dependency.
See [source-rule correspondence](types-review.md) for the pinned specification
and axiom audit. Reproduce the checks from this repository:

```sh
lake build
lake env leanchecker Hstar.Boox
lake env leanchecker Hstar.Box
lake env leanchecker Hstar.TypeExamples
lake env leanchecker --fresh Hstar.TypeExamples
```

Fresh replay of `Hstar.TypeExamples` checks all imported declarations,
including the BOOX/BOX proofs, in a fresh environment. Replay uses Lean's
kernel. It is not an implementation-independent verifier.
