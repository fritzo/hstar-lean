# A callback stream that recognizes its own indices

One finite program gives both the domain of iteration and a way to
compare functions there. Its comparison law works on **any** orbit.

An orbit starts at a seed `z` and iterates a step `s`. Call state
number `n` by the name `x n`, starting at zero. For any program `k`
define `R` by the least fixed point of the following recursion.

```text
R f x = k x (f z) (R (f ∘ s))
```

Juxtaposition is application, `∘` is composition and `f` is an
arbitrary callback. When `k` is identity this makes a pair. Its first
component is `f z` and the rest is the stream for `f ∘ s`.
[Loop.unfold_at](../Hstar/Oracle/LoopStream.lean) proves the equation
by computation in any combinatory algebra.

## Comparison by an invariant

Callbacks agreeing at every visited state have the same stream.
The first `n` unfoldings from the least behavior use only the first
`n` outputs. [Loop.Agree.stream](../Hstar/Oracle/LoopAgreement.lean)
passes to the limit in the completion. Even `k` that fail to preserve
joins are allowed.

The [orbit clause](loop-clauses.md) checks agreement by a loop
invariant. It must hold at the seed, survive a step, and imply equality
of the outputs. All three proofs may use a common assumption about the
environment. The conclusion is an equation on programs.
[Loop.invariant_valid](../Hstar/Oracle/LoopInvariant.lean) checks
this rule for arbitrary programs supplied as seed and step.

## Exactness of the domain

Reading back the outputs needs just two local decoding equations.
Write `K a b = a`, `inr x a b = b x` and `box x f = f x`. Require
`k z = K` and `k (s x) = inr x` at each visited `x`. Then

```text
R f (x n) = f (x n)
R f ≤ R g    iff    f (x n) ≤ g (x n) for every n
D x          iff    (λf. R f x) = box x
             iff    x is visited
```

Here `≤` is observation order, `λ` is abstraction and `D` is the
domain. The first equation follows by induction. For the reverse
comparison apply agreement to the join of `f` and `g` and to `g`.
For the last implication use the
[previous restriction](pointwise-restrictions.md) to this orbit.
Every function agrees on the orbit with its restriction. An input
reading every callback correctly must therefore read every restricted
callback correctly as well. The old domain theorem puts that input on
the orbit. Thus the restrictions have the same domain and comparisons.
Whether they agree off the orbit is a separate question.

## Two ways to use order for sets

Boxing works on exactly the carriers admitting comprehension by zero
sets. On `D`, let an arbitrary program `p` denote the set of `x`
with `box x ≤ p`. Name a set by joining the boxes of its members.
If a finite test isolates each point, applying a box to that test
distinguishes it from the join of all the other boxes. Conversely,
naming just the complement of each singleton supplies isolating tests.
[Upper.full_iff and Upper.powerset](../Hstar/Oracle/UpperBoxes.lean)
prove the equivalences. The completed join need not have a finite name.

Some carriers admit `x ≤ p` directly. The exact criterion is that no
point is below the join of the others. The
[complemented singletons](center-arithmetic.md) pass this test.
[Upper.realizes_iff and Upper.direct_power](../Hstar/Oracle/UpperPower.lean)
check both claims. Set quantification may range over **all** programs.
The two complement equations can still pick out canonical
representatives for reasoning about union and intersection.

## Review

Names are relative to `Hstar.Observation.Completion.Reflection`.
The [proof translation](loop-arithmetic.md) derives formation and
induction within the finite calculus.

```sh
lake build Hstar.Oracle.UpperPower Hstar.Oracle.LoopInvariant Hstar.Oracle.LoopClauseExact
lake env leanchecker Hstar.Oracle.LoopDomain Hstar.Oracle.LoopInvariant Hstar.Oracle.UpperBoxes
```
