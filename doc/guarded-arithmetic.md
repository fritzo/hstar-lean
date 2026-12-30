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

## Two program equations certify the orbit

The [guard theorem](../Hstar/Oracle/OrbitSplit.lean) needs no initial
point selectors. Let `E` enumerate the orbit of `z` under `s`. Write
`G f p = E (S p f)`, where `S p f x = p x (f x)`. The exact hypotheses
are two closed equations.

```text
k z = K
G (k ∘ s) = G R
```

The apparent circularity is that the usual proof of pointwise
comparison under `G` needs a selector for each datum. Instead define
`inspect p q x = k x p q`. Splitting the enumeration into seed and tail
and passing both branches through the guard callback gives

```text
G f (inspect p q) = p (f z) ⊔ G (f ∘ s) q
```

Here `⊔` is join. The callback for the second equation sends a datum
`x` and a decoded value `v` to `v p q (f (s x))`.
Start with `p = I` and `q = BOT` (the bottom program). The result is
`f z`. Then take `p = BOT` and reuse the previous selector as `q`.
Every iteration moves evaluation one step along the orbit.
This proves `OrbitSplit.probeBox`. In particular the guard equation
can be read pointwise on the entire orbit. The converse follows by
taking joins. Only the forward direction needed work.

The [recursive diagonal](../Hstar/Oracle/OrbitData.lean) computes these
selectors on data. It yields a rank-zero domain test, distinct iterates
and completed zero sets for all subsets. The [power set
example](../Hstar/Oracle/OrbitStages.lean) satisfies both equations.
For its very same constructor no decoder can satisfy the former global
law. This strictly enlarges the class of presentations. It says nothing
about an increase in consistency strength.

## Finite conversions and meaning

The [finite instance](../Hstar/Oracle/LocalSyntax.lean) separates the
constructor used as data from the two tags used in case analysis.
It reuses the earlier finite quotient instantiated with the tags
`K` and `R` and identity decoder. Consequently its global equations
about the right injection concern only `R`. The data frame changes
the seed, successor and two arithmetic abbreviations.

[Equation](../Hstar/Oracle/LocalEquations.lean) adds four conversions.
One is seed decoding at a constant argument. The remaining three
calculate application of a constant program, application of a right
injection and a single unfolding of the parameterized fold. Their
proofs use no equation at a successor. Further sound equations may be
supplied by the ambient theory. The power set instance supplies none.

[LocalData.model](../Hstar/Oracle/LocalModel.lean) interprets the rules
in the completion. [LocalData.exact_output](../Hstar/Oracle/LocalAdequacy.lean)
gives an equivalence for **every** source formula under matching
assignments. The representation of arbitrary subsets by completed
programs is used at the set quantifier. Finite syntax for the formula
does not require a finite name for each possible argument.
