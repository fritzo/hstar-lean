# Arithmetic on generated inputs

One local decoding judgment suffices for the full proof translation.
[Rules.full](../Hstar/Oracle/GuardedTranslation.lean) sends each derivation
of `Power.Deriv .full`, including formulas with free parameters, to
a sequent. The source is the repository's two-sorted Hilbert calculus
with unrestricted comprehension. This is a syntactic reduction relative
to that calculus.

## What the rules assume

Fix a seed `z`, a successor program `s`, a decoder `k` and a query
`d` recognizing data. Write `K x y = x`, `I x = x`, `R x a b = b x`
and `f ∘ g` for composition. Write `p |- q` for entailment in a shared
environment. In particular `eq f g` compares the two programs *applied*
to that environment. The decoder needs just

```text
k z = K
d |- eq (k ∘ s) R
```

The first is used as a conversion of constant functions. The second
can be pulled back along a program `y` whenever the current assumptions
prove that `y` produces data. [Machine.foldNext](../Hstar/Oracle/GuardedDecoder.lean)
opens the fixed point once. It replaces the decoder result at `s y`
before applying either branch. The recursive callback is unchanged,
so there is no assumption that arbitrary higher-order contexts preserve
agreement on data. The same judgment gives disjointness and injectivity.

## What disappeared

The [rules](../Hstar/Oracle/GuardedFormation.lean) use eleven logical
clauses, seed and successor formation, local decoding, induction for
one zero set and comprehension. The last two are distinct obligations.
The test for induction asks whether the second field of the environment
returns bottom on the first. Substitution changes that predicate.
Comprehension supplies a zero set agreeing with any ranked query,
so induction transfers. Case analysis follows by ignoring the induction
hypothesis. No predecessor or separate cases rule occurs.

Closure under binary folds is itself proved by this induction. In the
successor step, the first field is already known to be data. Substitution
of equals transports the formation judgment across the local fold
equation. The direct translator keeps this evidence through all uses
of successor elimination. The earlier unguarded intermediate calculus
would discard it.
