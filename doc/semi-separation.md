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

A useful next test is the normal form

```text
g h x = h (x (h x)).
```

Here the residual argument depends on the same head variable h. It is not
simply `CB t` for a fixed closed t. A successful structural argument must
handle this shared dependency using a compatible assignment of probes.
The immediate task is to produce and check a finite generated clash for
this example, then identify an invariant and a decreasing measure that
extend to open subterms. This is a better gate for an annotation engine
than implementing all of its proposed syntax first.

The analogous difficulty in A is a retraction head whose residual
arguments themselves depend on that retraction's input. The current
continuation saturation supplies sound nested interactions, but neither
development yet reconstructs arbitrary such dependencies.
