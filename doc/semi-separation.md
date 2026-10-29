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

The analogous difficulty in A is a retraction head whose residual
arguments themselves depend on that retraction's input. The current
continuation saturation supplies sound nested interactions, but neither
development yet reconstructs arbitrary such dependencies.
