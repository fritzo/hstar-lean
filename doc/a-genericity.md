# Genericity of A

A callback can ask for a retraction and a section. If several callbacks
can each succeed with some admissible pair, they can all succeed with
the **same exact pair**. This note explores what that lets us share.

Work in the concrete contextual H* quotient. Write p = (r,s) for a pair,
admissible when r ∘ s ≤ I and exact when r ∘ s = I. Write f[p] for f r s.
A f takes the join over admissible instances. In equations below,
A (λr s. M) binds both variables in M. All callbacks and consumers denote
closed SKJ behaviors.

## Checked equational laws

[Ordinary fusion](../Hstar/A/Join.lean) moves a join-preserving consumer
through A. [Fusion](../Hstar/A/Fusion.lean) gives a second sufficient
condition. Let C and D be closures with finite ranges. Then for arbitrary
f, g and H we have

```text
H (C (A f)) = A (λr s. H (C (f r s)))

H (C (A f)) (D (A g))
  = A (λr s. H (C (f r s)) (D (g r s)))
```

The Lean names are `aBind_finite_fusion` and `aBind_finite_share` in
`Hstar.Observation.Behavior`. The argument k is the compiled callback
on the right. Its equation hk specifies the behavior required of it.
The range certificates are finite supersets of all cast outputs.
`FiniteShape.sound` supplies these via its `range` field.

For example, BOOL sends the join of true and false to TOP, while the
join of their separate casts is J. Nevertheless

```text
BOOL (A f) = A (λr s. BOOL (f r s)).
```

Thus a conflict detected by this cast can already occur inside a single
instance. The consumer may duplicate the cast value. In the binary rule
both callbacks may use the pair in unrelated ways.

For equational saturation, require evidence for each intermediate cast.
Keep the same bound variables in both branches, including duplicated
uses inside f and g. The rule gives an equality. Whether combining the
binders saves work depends on which subterms are already shared.

## Why fusion works

Let P(b) be the canonical exact pair at width (2b + 3)(b + 1).
[Eventual](../Hstar/A/Eventual.lean) proves that every successful stack
observation of A f succeeds on P(b) f for all sufficiently large b.
Every sample lies below A. A failed upper bound has a separating stack,
so the truth of each fixed comparison P(b) f ≤ z eventually agrees with
A f ≤ z. Taking the largest threshold handles any finite batch.

Here are two uses of that argument.

* `aBind_eventually_of_finite_image` assumes only that the values P(b) f
  lie in a finite set Y. Eventually the comparisons agree for all y in Y.
  Take y = P(b) f to get A f ≤ P(b) f, hence equality.
* `IsClosure.eventually_sample` compares the raw results against the
  finite range of C. Eventually A f ≤ C (P(b) f). Idempotence gives
  C (A f) ≤ C (P(b) f), and monotonicity gives the converse.

For fusion, every instance on the right is below the left side. Pick
one budget beyond both cast thresholds and that instance attains the
left side. This explains why arbitrary H is safe. Merely knowing that
H has finite range would not justify this proof.

See [sampling A](sampling-a.md) for executable bounded trials and the
distinction between agreement on a comparison and equality of a value.
No fixed finite pool suffices for all callbacks. The threshold depends
on the requested observations.

## Transfer laws

[Transfer](../Hstar/A/Transfer.lean) works in the same namespace.

**Exchange.** `aBind_exchange` proves

```text
A (λr s. A (λt u. F r s t u)) = A (λt u. A (λr s. F r s t u)).
```

Compare both sides with an arbitrary upper bound. Applying the head
rule twice leaves two independent universal quantifiers over admissible
pairs. This argument allows the body to use all four variables freely.
It gives no license to identify the two pairs.

**Finite simultaneous success.** `aBind_shared_trace` packages this rule. For each of finitely many callbacks
and stacks, suppose some admissible instance converges on that stack.
The witnesses may differ. By the head rule each observation succeeds
on A, hence eventually on every P(b). One sufficiently late exact pair
works for all of them. Any subsequence whose budgets tend to infinity
retains this property. No monotonicity in width is required.

**Pointwise sharing.** Suppose that for each x the sampled values
f[P(b)] x lie in a finite set, and likewise for g. The sets can depend
on x. If a callback k satisfies

```text
k[P(b)] x = op (f[P(b)] x) (g[P(b)] x)
```

for every b and x, then `aBind_pointwise_share` gives

```text
(A k) x = op ((A f) x) ((A g) x).
```

Fix x. Both arguments eventually stabilize, so the sampled left side
eventually equals the proposed answer z. By
`samplePair_eventually_apply_le`, comparison with z eventually agrees
with comparison of (A k) x against z. This gives the upper bound.
Any sample attaining z supplies the lower bound. We need no monotonicity
of op. Existence of a behavior k implementing the sample equation is
a real restriction, especially for discontinuous operations.

**Testing logic.** When the sampled f and g are [tests](testing-logic.md),
each result at x is in {BOT,I,TOP}. Thus `aBind_testAnd` proves

```text
(A f) AND (A g) = A (λr s. (f r s) AND (g r s)).
```

The same pair suffices for both tests at a given input. The proof
never requires a pair realizing the two entire functions. A passing
instance can coexist with an error, which wins in the join.

**Closure transfer.** Write C = A g and G_b = g[P(b)]. Assume every
G_b is a closure. Then `isClosure_aBind_of_frequently` requires only
that for each x, arbitrarily late budgets satisfy G_b x = C x.
Extensivity follows from G_0 ≤ C. For idempotence, pick such a budget
late enough for the comparison G_b (C x) ≤ C x to agree with
C (C x) ≤ C x. The sampled comparison holds because

```text
G_b (C x) = G_b (G_b x) = G_b x = C x.
```

In particular `isClosure_aBind_of_pointwise_finite` applies when
{G_b x | b : Nat} is finite for each x. This gives a sufficient
[closure criterion](a-generator-closure.md) without mixed absorption.
Compare [prenex attainment](../Hstar/Hereditary/PrenexClosure.lean),
which fixes a source weight bound and attains whole results even when
the output type has infinite range.

In the completed semantics a common finite closure below every exact
instance gives [whole-function attainment](finite-closures.md#a-maximum-instance)
and transfers finiteness as well as idempotence.

## Closure transfer without attainment

Write C for A f and C_b for P(b) f. Suppose each C_b is a closure.
[SampleTransfer](../Hstar/A/SampleTransfer.lean) proves that C is a
closure exactly when, for every input x, budget b and finite set D of
budgets, the following bound holds.

```text
C_b (join of C_d x over d in D) ≤ C x
```

Necessity follows from monotonicity and idempotence. For sufficiency,
the samples cover every trace of C x. Continuity reduces each observation
of C_b (C x) to a finite join, and a second use of sampling bounds C (C x).
The theorem is `isClosure_aBind_iff_finite_joins`.

It suffices that arbitrarily late samples dominate each such finite
batch at x (`isClosure_aBind_of_frequent_bounds`). In particular the
sampled values may increase monotonically. No bound on image size is
required.

For an explicit example, [PairClosure](../Hstar/A/PairClosure.lean)
takes f r s x = ⟨r,s⟩ ⊔ x. Each instance is a closure and C x = A ⊔ x
is a closure. At BOT even a finite join of arbitrary admissible
instances misses the full answer by the width probe. Consequently
the sampled image at BOT is infinite. See `joinPairClosure_no_finite`
and `joinPairClosure_infinite_samples`. This example witnesses the
finite-join criterion without any claim of monotone samples.

## A join of closures can fail idempotence

[The counterexample](../Hstar/Counterexamples/AClosureTransfer.lean)
uses the finite SKJ term `Term.duplicateClosure`. With p = ⟨r,s⟩, set

```text
G(p) = V (λy. let z = p ⊔ y K in ⟨z,z⟩)
C    = A (λr s. G(⟨r,s⟩))
D    = A (λr s. ⟨⟨r,s⟩,⟨r,s⟩⟩).
```

1. Every G(p) is a closure by construction, even without admissibility
   (`duplicateClosure_instance`).
2. G(p) BOT is exactly ⟨p,p⟩. The first step requires at least this
   much and the result is already fixed. Hence C BOT = D
   (`duplicateClosure_bot`).
3. D K recovers A. Thus every G(p) D contains at least ⟨A,A⟩.
   But D is strictly below ⟨A,A⟩ by the cross-component test below.
   Hence C (C BOT) is strictly above C BOT
   (`not_isClosure_aBind_duplicateClosure`).

This rules out unconditional transfer even for generators with an
explicit outer V. It must therefore violate the finite-join criterion above. The failure at BOT is already visible in the
first output. A sample preserving that whole output would have to
represent A in its first field.

## Where sharing fails

Separate successful observations can be demanded together. Feeding
the retraction of one instance the section of another can change the
answer. For every shared pair, r (s BOT) = BOT. Independent choices can
give TOP. See `aBind_duplicate_strict` in [Reduction](../Hstar/A/Reduction.lean).
This is why the binary law retains both casts.

[Raw polynomial casts](../Hstar/Polynomial/Sample.lean) give a sharp
boundary. One unrestricted payload lets the callback store the pair and
the consumer recover it. Even one comparison may then require multiple
instances. All-nullary signatures have finite range and admit fusion.

## The topology of observations

[Topology](../Hstar/A/Topology.lean) equips `ObservedPair` with the
topology generated by sets of admissible pairs on which a callback
succeeds on a given stack. `ObservedPair.tendsto_sample` proves that
one sequence converges to every point. Every nonempty open therefore
contains a tail of the samples, so two nonempty opens intersect
(`ObservedPair.irreducible`).

A generic point for the whole space would belong to every nonempty
open. Its callback results would contain every trace of A. Apply the
[width probe](../Hstar/Polynomial/FiniteWitness.lean) to that singleton.
At some width A returns TOP while the point returns BOT, a contradiction
(`ObservedPair.not_generic`). Thus even existence of generic points for
all irreducible closed sets fails (`ObservedPair.not_quasiSober`).

[GenericPoint](../Hstar/A/GenericPoint.lean) identifies the point for
one live pair. A point of the sobrification is an irreducible closed
set. It satisfies an open observation when it meets that open.
`ObservedPair.generic_accepts` proves that the whole space satisfies a
closed callback on a closed stack exactly when the machine with one
fresh pair exposes a head. Even preserving only successful runs forces
this point (`ObservedPair.generic_unique`). Indeed every basic open can
be presented by closed terms. Irreducibility combines finite demands,
so the closed set meets every nonempty open and must be the whole space.
Contextual order with live names and nested binders remains open.

## Directions for investigation

**Nonstandard interpretation.** In an ultrapower indexed by budgets,
a nonprincipal ultrafilter contains every eventual tail. The sequence
of exact pairs should therefore realize the standard positive demands
in a structure naming the observation predicates. Specify the signature
and investigate whether this explains any fresh-name laws beyond head
observations. Transfer alone does not establish contextual adequacy.

**Polymorphism.** Compare [Longo, Milsted and Soloviev on genericity](https://lics.siglog.org/archive/1993/LongoMilstedSolovie-Thegenericitytheore.html).
Their question concerns equality at a generic type. Here a sequence of
pairs answers finite observational demands on untyped callbacks.
Can a logical relation turn this into useful uniformity results for
typed programs? No parametricity theorem is claimed here.

## Review

```sh
lake build Hstar.A.Fusion Hstar.A.Transfer Hstar.A.Topology Hstar.Counterexamples.AClosureTransfer
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Counterexamples.AClosureTransfer
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.A.Transfer
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.A.Topology
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.A.Fusion
lake test
```
