# Finite-pair decomposition: cases and obstructions

This is the working mathematical argument after the review at `8252292`.
Completeness of the original generated candidates is still open. A itself
was proved definable by checked enumeration at `f88067c`; see the
[A review guide](a-review.md). The results below isolate decomposition cases
and failed routes for the earlier candidates.

## Reduction to finite normal pairs — proved

`Pair/Approximation.lean::pair_context_bohm_approx` successively approximates
both components of an admissible pair in the actual observation context.
It preserves admissibility by downward closure. Consequently, for any
candidate upper bound z,

```text
all admissible Church pairs ≤ z
  iff
all admissible pairs of finite normal Böhm trees ≤ z.
```

This equivalence is checked as `admissible_pair_bound_iff_bohm`. It does not
assume compactness or demand one finite generated stage for an entire pair.

## Induction on the retraction

### Bottom — proved

`⟨BOT,s⟩ ≤ ⟨BOT,TOP⟩`, and the latter is a seed. This covers the whole pair.

### Join — admissibility proved, coverage open

```text
Admissible (r₁ ⊔ r₂) s
  iff Admissible r₁ s and Admissible r₂ s.
```

`Algebra.admissible_sup_left` proves this. Covering the two component pairs
separately does not yet cover their join in the retraction slot. In fact,

```text
⟨r₁ ⊔ r₂,s⟩ ≤ ⟨r₁,s⟩ ⊔ ⟨r₂,s⟩
```

is false even within the admissible family. A checked example is

```text
u q = q K BOT
v q = q (K I) BOT
s   = BOT.
```

Both u and v are strict, so all three retractions u, v, and `u ⊔ v` are
admissible with section BOT. But

```text
u u = BOT,   v v = BOT,   u v = I.
```

The callback `λr s.r r` therefore rejects both separate Church pairs and
accepts the pair with joined retraction. See
`Pair/JoinObstruction.lean::admissible_pair_sup_counterexample`.

This is an obstruction to distributing Church pairing, not a counterexample
to the generated supremum: the whole joined pair in this example is below
the existing `(DIV,BOT)` seed. A successful join induction must account for
such joint coverage. No general amalgamation theorem is currently proved.

The first nontrivial shared-section join case is now solved in
`Archive/ExchangeJoin.lean`. If `Admissible (I ⊔ C) s`, then `s ≤ I` and `s ≤ C`,
whose greatest definable common lower bound is `λf x y. f BOT BOT`.
The generated pair `compose(pre(safety), post(pre(safety)))` has this
section and a retraction above both I and C. It therefore covers the
whole pair `(I ⊔ C,s)` jointly. The finite normal proof merges two spine
comparisons under the same environment; Böhm density handles arbitrary s.
This does not establish general join amalgamation.

A possible computable rule is to join retractions of two certified pairs
whose section is syntactically identical. This is sound. Whether certificates
with that sharing can cover every needed finite observation is open; semantic
agreement cannot simply be treated as a decidable side condition.

### Nonzero head form — partial analysis

Every admissible retraction is strict and hence below DIV (proved previously).
For a finite normal nonzero head branch, strictness forces the head variable
to be the first input, giving the shape

```text
λq y₁ ... yₙ. q M₁ ... Mₖ.
```

A branch headed by another bound variable would remain observable at q=BOT
by supplying TOP for that other variable. This head condition is now checked
in `Bohm/Strictness.lean`: `strictHeads_iff` decides strictness of a finite
normal tree by inspecting only its outer heads, ignoring all head arguments.
Every surviving head must be the distinguished first input; joins require
this of every branch, and newly bound variables are not eligible heads.
`admissible_strictHeads` derives the condition from admissibility.

The residual arguments Mᵢ may depend on q. That nonlinear interaction is
not eliminated by knowing the head shape. The evaluation case, where M is
independent of q, already exposes the need for additional partner structure.

## Evaluation and continuation — proved local moves

Write `E_m q = q m`, `C x f = f x`, and

```text
J_r x f = r (f x).
```

The continuation pair `(E_I,C)` is exact. For every admissible pair `(r,s)`,

```text
(E_s, J_r)
  = compose((E_I,C), pre(post((r,s)))).
```

`ContinuationPairs.lean::continuation_lift` checks this identity and the
resulting admissibility. Applied to `(push,pull)`, the result dominates the
projection/injection stress pair `(E_K, λx f.f x BOT)`, since `K ≤ pull`.
Thus one continuation seed and the existing operations suffice for this
particular coverage statement. No seed has yet been added to the old family.

The review's stronger continuation section is also exact:

```text
C_S x f = semiCandidate f x,
E_I (C_S x) = x.
```

It dominates C and is strictly larger: `C_S BOT K = TOP`, whereas
`C BOT K = BOT`. This uses only the already proved SEMI equations and arity
checks; full SEMI raise is not assumed.

The still larger exact section

```text
T x f = x ⊔ semiCandidate f x
```

also dominates K. T is the greatest admissible section for E_I. Indeed, if
`f ≤ I`, admissibility bounds `s x f` by `s x I ≤ x`; otherwise SEMI raise
makes `T x f = TOP`. The earlier conditional theorem
`evalAt_identity_greatest_section_of_raise` is now discharged by
`Semi.lean::evalAt_identity_greatest_section`, using the independent SEMI
proof at `b6733c1`. This completes the evaluation-at-I case; arbitrary A
completeness remains open.

## Greatest partners are not a general solution — proved obstruction

The suggestion to pair every finite retraction with its greatest section
cannot apply to all retractions. Let `d q = q q` and use u,v above. Both
constant sections `K u` and `K v` are admissible for d, because `u u = v v = BOT`.
But no admissible section can dominate both: its value at BOT would be above
`u ⊔ v`, whose self-application is nonbottom since `u v = I`.

`Pair/JoinObstruction.lean::selfApply_sections_no_upper` checks the stronger
statement that these sections have no common admissible upper bound.
Thus a decomposition using greatest partners needs a restricted class of
retractions, such as the adjoint ones, or a family of compatible partners.
This does not refute definability of their Church-pair aggregate.

## Current next question

The bottom case and the elementary greatest-partner cases are solved. The
continuation move handles one previously unexplained stress pair. The join
case and nonlinear head interactions remain the central obligations.

The next experiments should test the stronger continuation sections and
callbacks that use a retraction multiple times. New generators must have a
checked admissibility proof; bounded lack of a witness is not a refutation.
In parallel, a game-based reconstruction of a finite successful interaction
may supply the compatible partners needed for the join case, without
assuming a globally greatest partner or literal generation.

## A fixed continuation section: arities are insufficient — proved

The first shortened research cycle tested whether `R_all` might be greatest
for the continuation section C. It is not. The exact retraction

```text
D q = q K BOT
D (C f) = f
```

is not below `R_all`. With `d x = x x`, the separating probe is

```text
D d I BOT = I,
R_all d I BOT = BOT.
```

`ContinuationCoverage.lean::continuationDiscard_not_le_all` checks this for
the entire closure, using its finite unfolding supremum, rather than just
testing finitely many arities. This refutes a possible greatest-partner
claim for `R_all`; it does not refute coverage by the old aggregate.

The same file proves a sound nonlinear rule retaining the shared section:

```text
N R q = q (K (R q))
R ∘ C ≤ I  implies  (N R) ∘ C ≤ I.
```

Indeed, `(N R) (C f) = R (C f)`. This is a genuine interaction rule rather
than a join of linear queries: `N R_0` does not preserve binary joins. One
checked witness uses

```text
p k = k (K push) I,
q k = k (K lower) BOT.
```

Both separate inputs produce BOT under `N R_0`, while their join produces
TOP. This suggests closing a common-section family under nested extraction,
in addition to arity changes and retraction joins. Coverage of arbitrary
admissible finite pairs remains open.

## A finite saturation of these common-section moves — proved

`Archive/ContinuationSaturation.lean` combines the local moves without a quotation
interpreter or a new primitive. From every old generated pair `(a,b)`, form
the continuation retraction `q ↦ a (q b)`. Its admissibility follows from
`a (b f) ≤ f`. The old finite aggregate computes their aggregate:

```text
R_G q = generatedPairs (λa b. a (q b)).
R_*   = V (continuationNext ⊔ continuationNest) R_G.
```

All three operations preserve the same continuation section. The checked
theorem is `R_* ∘ C = I`. `ContinuationBuilt.le_saturated` proves coverage
of every finite construction from generated-pair queries and tuple arities,
using arity changes, nonlinear nesting, and shared retraction joins.

This also absorbs D without adding a special seed: `K ≤ pull` implies

```text
D q = push (q K) ≤ push (q pull) ≤ R_G q.
```

Consequently `R_all ≤ R_*`, with the reverse inequality false. The witness
is a finite closed SKJ term (`Term.continuationSaturated`). The original A
candidate and original SEMI family are unchanged.

This is a coverage theorem for an explicitly generated fragment, not a
structural classification of all admissible finite normal retractions.
The next mathematical obligation is to reconstruct a finite successful
interaction with an arbitrary admissible normal pair using sound local
moves. Even with section C fixed, such a reconstruction is still missing.
There is no claim that R_* is greatest. Further enlargements should be
driven by a failed reconstruction case, not by an assumption that enough
sound operations eventually establish completeness.
