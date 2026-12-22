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

## Consequences to package as lemmas

**Finite simultaneous success.** For each of finitely many callbacks
and stacks, suppose some admissible instance converges on that stack.
The witnesses may differ. By the head rule each observation succeeds
on A, hence eventually on every P(b). One sufficiently late exact pair
works for all of them. Any subsequence whose budgets tend to infinity
retains this property. No monotonicity in width is required.

**Testing logic.** Suppose each f[p] and g[p] lies in {BOT,I,TOP}.
For the parallel conjunction of [tests](test-degrees.md) this predicts

```text
(A f) AND (A g) = A (λr s. (f r s) AND (g r s)).
```

Apply the finite-image lemma twice, intersect the tails and use
monotonicity. The same argument works for any fixed finite number of
finite-valued arguments. Take care with the word “pass”. A passing
instance can coexist with an error, which wins in the join. Positive
convergence and passing exactly are different predicates.

**Closure transfer.** Write C = A g and G(p) = g[p]. Suppose all exact
G(p) are closures and for each x the sampled G(P(b)) x have finite
image as b varies. Extensivity follows from any one exact instance.
Apply finite-image attainment to the callbacks evaluated at x and C x.
For one common p we get

```text
C (C x) = G(p) (C x) = G(p) (G(p) x) = G(p) x = C x.
```

This would give a sufficient [closure criterion](a-generator-closure.md)
without comparing different instances under composition. The finite set
may depend on x. Compare [prenex attainment](../Hstar/Hereditary/PrenexClosure.lean),
which fixes a source weight bound and attains whole results even when
the output type has infinite range. Neither argument immediately replaces
the other.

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

## Directions for investigation

**Topology.** Give admissible pairs the topology generated by positive
callback observations, one callback and finite stack per subbasic open.
Finite simultaneous success implies that every finite intersection of
nonempty opens is nonempty. This makes the space irreducible. For each
point the [width probe](../Hstar/Polynomial/FiniteWitness.lean) supplies
a nonempty open missing it. Thus the whole space has no generic point
and is not sober. These are mathematical deductions awaiting Lean proofs.

**Generic pair conjecture.** Sobrification adds a point for the entire
irreducible space. Does satisfaction at that point characterize the
fresh pair in the operational semantics? Start with one live name and
closed callback stacks. Full contextual order with live names requires
a separate argument, especially for nested binders. Identifying the
point with an unrestricted Church pair would ignore the sharing failure.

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
lake build Hstar.A.Fusion
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.A.Fusion
lake test
```
