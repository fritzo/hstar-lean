# Induction by absorption

One equation on an arbitrary program suffices for induction through
a positive transformer. It gives an equation on the least fixed point,
usable directly in program congruence. The same positivity condition
also lets us [export logical proofs as equations](pointwise-restrictions.md).

## The rules

Write `Y U` for the least fixed point of a program `U`, `I x = x`,
`K x y = x` and `∘` for composition. The following implications hold
in the completed observation model. Both `Positive` and `Scope` are
unary predicates on programs.

```text
                                       => Positive I
Scope r                                => Positive (K r)
Positive U, Positive V                 => Positive (U ∘ V)
Positive U, Scope r                    => Scope (U r)
Positive U                             => Scope (Y U)
Positive U, (U s) ∘ s = U s            => (Y U) ∘ s = Y U
```

There is **no assumption on the invariant** `s` in the last rule.
For example, with `J` denoting join, let `s = J (DIV ∘ p)` where
`DIV` detects non-bottom inputs. This mask preserves arbitrary
functions exactly on the zeros of `p`. Absorbing the mask proves the
zero test on the entire domain of the fixed point. Other invariants
may forget information without being masks.

## What positivity means

Compare two programs by the information one uses and the other preserves.
Write `D r` for the inputs `x` with `r f x = f x` for every callback
`f`. This is the single equation `C r x = C I x`, with `C a b c = a c b`.
Write `≤` for observation order.

* `Uses r s` means that `r f ≤ r g` follows whenever `f x ≤ g x` for
  all `x` in `D s`.
* `Scope r` means `Uses r r`. It is the earlier restriction property.
* `Positive U` means `Uses r s` implies `Uses (U r) (U s)` for all
  programs `r,s`, including those without a scope certificate.

The binary relation is used **only in the proof of the rules**.
It is transitive. If `Uses r s`, then `D r` is included in `D s`
and `r ∘ s = r`. Each converse holds under an appropriate hypothesis.
Domain inclusion suffices when `r` has scope. Absorption suffices when
`s` has scope. See [SamplingPositive](../Hstar/Oracle/SamplingPositive.lean).

## Why induction works

Absorption by `s` implies that `D (U s)` is included in `D s`.
Suppose `Uses r s`. Positivity gives `Uses (U r) (U s)`, so the
inclusion gives `Uses (U r) s`. The least behavior trivially uses
only evaluations in `D s`. Thus so does every finite iterate of `U`
from below, and directed continuity gives `Uses (Y U) s`. Taking
`s = Y U` and using the unfolding equation for domain inclusion
already proves scope.

This gives two exact leastness theorems. The domain of `Y U` is the
intersection of the domains of **all** `s` with `D (U s) ⊆ D s`.
It is also the intersection when we impose the stronger equation
`(U s) ∘ s = U s`. In both cases the fixed point itself attains the
intersection. These statements quantify over completed programs.
A separate argument is needed to identify the domain with a datatype
specified by an external generation rule.

## Which evaluations are forced?

There is a general criterion for an input `x` to inherit every equation
true on a set `A`. Every test vanishing on the points of `A` below
`x` must vanish at `x`. Vanishing means returning the least behavior.
To see necessity, compare the test with the annihilator of `x`,
which vanishes below `x` and returns the greatest behavior elsewhere.
Conversely, to deduce `f x ≤ g x` from this comparison on `A`, use
the annihilator of `g x` after `f`. Join converts order to equality.
Annihilators here are completed witnesses.

For a selectable set, each point has a test returning identity there
and bottom on every other point. The criterion picks out precisely
the set itself. Consequently a program that preserves evaluations on
such a set and uses only that set recognizes it exactly. This avoids
constructing a second recognizer to prove absence of extraneous points.

## Review

Names are relative to `Hstar.Observation.Completion.Samples`. See
[forced_iff and domain_exact](../Hstar/Oracle/SamplingForced.lean)
and [Positive.absorb, Positive.least and Positive.domain_induction](../Hstar/Oracle/SamplingInduction.lean).

```sh
lake build Hstar.Oracle.SamplingInduction
lake env leanchecker Hstar.Oracle.SamplingForced Hstar.Oracle.SamplingPositive Hstar.Oracle.SamplingInduction
```
