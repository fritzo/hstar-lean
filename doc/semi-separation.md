# Finite clash certificates for SEMI

This records the bounded SEMI pass after the continuation coverage work.
Full SEMI raise and A completeness remain open.

## Checked certificate rules

Write `conj(p,f) = p.r ∘ f ∘ p.s`. A `GeneratedClash f` consists of an
actual old generated pair p and a proof that `conj(p,f) = TOP`.
`SemiSeparation.lean` proves:

- Such a certificate implies `semiCandidate f = TOP`.
- A certificate for f lifts to one for `B f` using `postPair p`.
- It lifts to one for `CB f` using
  `composePair (push,pull) (prePair p)`.
- Certificates are upward closed in f, so a clash in a join branch suffices.

The equations behind the lifting rules are

```text
conj(post p, B f)  = B (conj(p,f)),
conj(pre p, CB f)  = CB (conj(p,f)).
```

Postcomposition sends TOP to TOP directly. Precomposition sends it to
`CB TOP`, whose push/pull check is TOP. Thus contravariant error bubbling
requires a real additional check.

## A higher-order case solved

Let `d x = x x` and `f h x = h (x x) = CB d h x`. Push/pull gives a
generated clash for d, and the precomposition rule gives one for f.
Consequently `semiCandidate f = TOP`.

The same file proves `headCheck f ≠ TOP`. Both elementary arity actions
send f to I, and `headCheck f ≤ f ⊔ I`. The latter is strict and hence
cannot be TOP. This supplies a finite normal example showing why outer
arity checks alone cannot prove full SEMI raise.

## The remaining theorem and next test

`semi_raise_of_bohm_clashes` uses observational Böhm density to prove that
the following certificate-completeness statement would imply full raise:

```text
For every closed finite normal Böhm tree b,
if b is not below I, construct a GeneratedClash b.
```

This statement is an explicit hypothesis of the bridge theorem, not an
axiom or an established result. The lifting rules cover errors embedded
through function arguments and results; they do not classify arbitrary
normal trees.

The shared-dependency test is now solved:

```text
g h x = h (x (h x)).
```

Here the residual argument depends on the same head variable h, so it is
not simply `CB t` for a fixed closed t. Let P be `(push,pull)` and write
`P[f]` for conjugation. Lean checks

```text
P[pre(P)[g]] = DIV,
P[DIV] = TOP.
```

Thus `composePair P (composePair P (prePair P))` is a concrete generated
clash, and `semiCandidate g = TOP`. Contravariant specialization changes
`g h x` to `h (push (pull x (h x)))`, retaining the two uses of h.
`mixedFeedback_specialize` and `mixedFeedback_checked_eq_div` record the
calculation, and `mixedFeedback_generatedClash` certifies the witness.

The next obligation is an invariant and decreasing measure for extracting
such witnesses from arbitrary open subterms. A promising refinement rule
replaces an atom by an arrow with two fresh atoms. It must preserve their
independence: identifying two separately introduced atoms is a clash, not
an ordinary unification step. Termination of a suitable checker and the
general clash-to-generated-witness theorem are still unproved.

## Generic type clashes — proved

`TypeClashes.lean` now interprets finite arrow types by generated pairs.
Exact atomic assignments yield exact pairs for every such type. All three
primitive annotation clashes have uniform witnesses:

- Different atoms: assign lower/raise to the expected atom, push/pull to
  the other atom.
- Arrow expected, atom supplied: assign push/pull to every atom. Every
  section is nonbottom; the extra application trips the DIV guard.
- Atom expected, arrow supplied: use k lower/raise moves followed by
  push/pull at every atom, where k is the supplied type's right-spine
  arity. The retraction reaches its terminal guard.

There is no freshness assumption between the atom and the arrow in the
last two rules: the arrow may contain that same atom repeatedly. These
lemmas therefore handle the cyclic-looking case without recursive
refinement.

The theorem `typeClash_iff_fingerprint_ne` also gives an exact criterion
for this particular kind of certificate. An exact generated assignment
can make `r_A ∘ s_B = TOP` precisely when A and B differ in right-spine
arity or terminal atom. Equal fingerprints make this cross composite
strict for every exact assignment, even if the domain subtypes differ.
This concerns a constant-TOP cross composite, not equality of interpreted
types; domain mismatches still need to be exposed inside an argument.

The general finite-tree extraction proof remains open. The next step is
to combine type-node clashes with the eta-shaped context that surrounds
the first syntactic mismatch.

## Eta-shaped error bubbling — proved

`EtaErrors.lean` defines finite patterns E by TOP and the constructor

```text
child(i,j,E) f x₁...xᵢ x y₁...yⱼ
  = f BOT...BOT (E x) BOT...BOT.
```

Every such pattern has a finite SKJ definition and a generated clash. No
permutation argument or simultaneous choice of unrelated witnesses is
needed. The two insertion operators are

```text
before(g) = K ∘ g ∘ push,
after(g)  = (B K) ∘ g ∘ (B push).
```

Conjugation by lower/raise undoes `before`; its post lift undoes `after`.
Start with the checked precomposition lifting rule on E, then insert the
required positions. `etaError_child_apply` checks the displayed formula
for arbitrary lists of actual arguments. `etaError_generatedClash` and
`denote_etaError` supply the witness and its finite compilation.

## Current route to full raise

The proposed extraction argument now has two checked endpoints:

1. A type-node mismatch can be converted to TOP using exact generated
   assignments (`TypeClashes.lean`).
2. Every finite eta-shaped context around that error has a generated
   clash (`EtaErrors.lean`).

The remaining middle theorem should compare a finite normal tree with an
eta-expanded variable, retaining a list of its pending arguments. A failed
comparison must yield a generated exact assignment whose decorated tree
dominates one of the checked eta-error patterns. At a matching head, keep
the failing child and replace the others by BOT. At a mismatching head,
its type and the expected type must have different right-spine fingerprints.

A full finite binary arrow type with distinct leaves is a candidate for
the variable assignment. It separates distinct nodes by their arity and
terminal atom. The proof must track scope and enough remaining type depth;
it cannot assume that independently bound variables have the same type.
Neither this open-term extraction theorem nor the final SEMI raise theorem
has yet been established.

The analogous difficulty in A is a retraction head whose residual
arguments themselves depend on that retraction's input. The current
continuation saturation supplies sound nested interactions, but neither
development yet reconstructs arbitrary such dependencies.
