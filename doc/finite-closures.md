# Finite closures, exact instances and bounded intersection

Work in the completed observation order. A closure C satisfies V C = C.
Its outputs are exactly its fixed points. FINITECLOSURE adds the hypothesis
that this range is finite. The Lean names below are in
`Hstar.Pomagma.Completed`.

Two uses of finiteness have different computational consequences. For A,
a whole result may already occur at a single exact pair. There is
[no total computable trial width bound](a-lowering.md#why-no-universal-budget-works)
for arbitrary callbacks. For P, an upper bound on the number of strict
increases gives a fixed amount of syntax to generate.

The [lowering pass](intersection-lowering.md) propagates these bounds
through higher-order expressions and emits closed SKJ for curried P.

## A maximum instance

Write F[p] = F r s for p = (r,s), with embedded concrete fields.
Suppose C is a finite closure and every **exact** pair (r ∘ s = I)
satisfies C (F[p]) = F[p]. Then

```text
F[p] = A F    for some exact p.
```

The callback F can be an arbitrary completed value. The witness attains
the full completed result, so it dominates every admissible instance.
The hypotheses only have to be checked on exact concrete pairs.

In fact every sufficiently late canonical sample p works. The earlier
[finite closure theorem](../Hstar/Pomagma/CompletedFiniteClosure.lean)
gives C (F[p]) = C (A F) eventually. Sandwiching gives

```text
F[p] ≤ A F ≤ C (A F) = C (F[p]) = F[p].
```

See `finiteClosure_eventually_maximum` and `finiteClosure_maximum` in
[CompletedMaximum](../Hstar/Pomagma/CompletedMaximum.lean). Any predicate
true of all exact outputs is consequently true of A F. No monotonicity
of the predicate is needed. For a finite family of such callbacks one
can intersect the eventual tails to retain correlations.

**Closure transfer.** Suppose all exact F[p] are closures above the same
finite closure C. Then P C fixes every F[p], since P C X = V (C ⊔ X).
The curried operator P C is itself a finite closure. Applying the maximum
theorem with this new base proves FINITECLOSURE (A F) by
`finiteClosure_bind`. Compare the [failure of unconditional transfer](a-genericity.md#a-join-of-closures-can-fail-idempotence).
The common lower bound is essential to this proof. A common finite upper
bound would be vacuous since TOP is one.

## Sampling with a reverse well-quasi-order

For a fixed callback, put y_b = C (F[p_b]) at canonical budget b.
Suppose every infinite sequence from these outputs contains i < j
with y_j ≤ y_i, where indices here refer to the chosen sequence.
Then y_b eventually equals C (A F).

Indeed, infinitely many failures would admit an infinite nonincreasing
subsequence. Let z be its first value. On this subsequence F[p_b] ≤ z
by extensivity. Eventually comparison against that one z agrees with
A F ≤ z, so C (A F) ≤ C z = z. The opposite inequality follows by
monotonicity, contradicting failure at the first value.

`eventually_sample_of_reverse_wqo` proves this local version.
`aComm_comp_of_reverse_wqo` assumes the condition on the whole range
and concludes ACOMM (H ∘ C) for arbitrary H. The proof factors through
`aComm_comp_of_attained`, which needs only one successful cast sample per
callback. The following infinite-range example satisfies the global condition.

For **one completed callback**, the reverse well-quasi-order condition
on the sampled cast image is also necessary. Eventual equality leaves
only finitely many exceptions. Equivalently, finitely many positive
stack observations of the uncast result force equality among the
canonical samples. Choose one separating stack for each exception.
Conversely all these observations eventually succeed simultaneously.
This last equivalence holds even for a consumer that is not a closure.
See [SampleCriterion](../Hstar/Pomagma/SampleCriterion.lean),
`eventually_sample_iff_reverse_wqo` and `eventually_sample_iff_finite_tests`.
These are existence results. They supply no algorithm for recognizing
that a batch suffices.

### Scott naturals above the infinite successor spine

Write N for the Scott natural cast `natType`, S for the Scott successor
constructor, and w for its least fixed point. Let K w be the constant
function returning w. The finite term

```text
C = P N (K w)
```

fixes exactly the N inhabitants above w. Its range in descending order is

```text
TOP, S TOP, S (S TOP), ..., w.
```

Indeed, a fixed point other than TOP cannot be bottom or zero, since
w starts with a successor. Removing the successor preserves both fixed
point conditions. If this process never reaches TOP, the input is below
every finite successor prefix ending in TOP. The uniqueness theorem
`le_infinite_successor` puts it below w. Conversely every listed value
is fixed. Testing the outer tag distinguishes TOP from S TOP and
successor reflects order, so every finite step is strict.
See [spineCast_fixed_iff and spine_strictAnti](../Hstar/SpineClosure.lean).

The same range, embedded, suffices for completed inputs. More generally,
`embed_range_of_wellFounded` shows that when a concrete function's outputs
admit no infinite strictly increasing sequence, its extension adds no
new values. The outputs on concrete approximations of one input form a
nonempty directed family. A maximal member is therefore greatest.

[SpineSample](../Hstar/Pomagma/SpineSample.lean) proves
`spine_completed_infinite`, `spine_completed_reverse_wqo`,
`spine_eventually_sample` and `spine_fusion`. Arbitrary completed callbacks
eventually give the exact cast result, and any completed consumer can
move through A after this cast. There is no uniform finite height bound
for the iteration argument below.

```sh
lake build Hstar.Pomagma.SpineSample
lake env leanchecker Hstar.SpineClosure Hstar.Pomagma.SpineSample
```

### Ascending chains versus infinite antichains

Does exact sampling for **every** completed callback force the entire
cast range to be reverse well-quasi-ordered?
[SamplingOrder](../Hstar/Pomagma/SamplingOrder.lean) resolves both halves
of this question in the observation completion.

* **Ascending chains are ruled out.** `wellFounded_of_eventually_sample`
  proves that if a completed closure C admits eventual exact sampling for
  every completed callback, then `Set.range (app C)` has no infinite
  strictly increasing chain (`WellFoundedOn (· > ·)`). Given a strictly
  increasing chain `y₀ < y₁ < ...` of C-fixed points, the completed
  callback `F = ⨆ n, eraseGate n (y n)` built from the
  [argument-erasure gates](../Hstar/A/Erasure.lean) evaluates to
  `y (sampleWidth b)` at budget b, while `A F` dominates every `y n`, so
  no budget attains `C (A F)`.
* **Infinite antichains can still admit universal exact sampling.**
  Let `botApp n z = z BOT ... BOT` (`n` copies of BOT). Define
  `antichainClosure` as the completed supremum of all concrete behaviors
  mapping each `botApp n` below itself. Then `antichainClosure_isClosure`
  proves it is a closure, and `antichainClosure_fixed_iff` proves its
  range is `{BOT, TOP} ∪ {embed (botApp n) | n : Nat}`:
  - The embedded `botApp n` form an infinite antichain separated by
    `det n`, so `antichainClosure_not_reverse_wqo` refutes reverse
    well-quasi-order.
  - Every trace missing `botApp 0` has a non-TOP head argument, which is
    killed by finitely many BOTs and therefore misses `botApp k` for all
    sufficiently large k. Any input mapped to TOP thus has a finite batch
    of traces excluding every `botApp n`, which every sufficiently late
    canonical sample retains.
  - Consequently `antichainClosure_eventually_sample` proves exact
    sampling for every completed callback, and `antichainClosure_fusion`
    proves `aComm (comp h antichainClosure)` for every completed consumer
    h. `exists_exact_sampling_not_reverse_wqo` packages this refutation
    in the completion. The same example has a finite program.

### A finite program for the infinite antichain

`Term.antichainCast` denotes exactly `antichainClosure`.
[AntichainCast](../Hstar/Pomagma/AntichainCast.lean) proves the equality
`antichainCast_eq` and the concrete separation `antichainCast_sampling`.
The latter says that the program is a closure, achieves eventual exact
sampling for every concrete callback, and has a range that fails the
reverse well-quasi-order condition. The equality also transfers the
results for arbitrary completed callbacks and consumers.

**Comparison by a right adjoint.** Write B(n) for `botApp n`, I for
identity and K x for the constant function returning x. DIV sends BOT
to BOT and every other input to TOP. Define

```text
L x y   = DIV y ⊔ x
R(0)    = I
R(n+1)  = L ∘ R(n)
```

The symbol ⊔ denotes join and ∘ denotes composition. At y = BOT, L x
returns x. Everywhere else it returns TOP. Thus z BOT ≤ x exactly when
z ≤ L x. Iterating gives three useful laws.

```text
B(n) z ≤ x    iff    z ≤ R(n) x
B(n) (R(n) x) = x
f ≤ B(n)      iff    f ∘ R(n) ≤ I
```

[BotAdjoint](../Hstar/Pomagma/BotAdjoint.lean) proves these as
`botApp_gc`, `botApp_right` and `le_botApp_iff`. The adjunction also
holds on completed inputs (`completed_botApp_gc`). In concrete terms,
R(n) x is the join of the function ignoring n arguments and returning x
with `killableUpper n`, the greatest behavior killed by n bottoms
(`botRight_apply`).

**Conflict detection.** SEMI sends an input outside the lower set of I
to TOP and every other input to BOT or I. The detector `det n` returns I
on B(n) and BOT on every other B(k). For input f take the join over n of

```text
(det n f) (SEMI (f ∘ R(n)) BOT).
```

Call this result T f. Each summand vanishes on every B(k). If f strictly
exceeds B(n), the detector is at least I by monotonicity and the argument
is TOP by the last comparison law. That one summand forces TOP.
[AntichainTest](../Hstar/Pomagma/AntichainTest.lean) implements T by a
least fixed point carrying B(n), K applied n times to I, and R(n).
`antichainTest_le_iff` proves the exact join specification on every input.

**One shift suffices.** Write V for the least closure above a behavior.
The final program is V G with

```text
G f = DIV (f BOT ⊔ f I BOT) ⊔ (λx. f (K x) BOT) ⊔ T f.
```

A fixed point f other than TOP must satisfy f BOT = f I BOT = BOT
and bound its own shift, the middle summand. It therefore bounds every
iterated shift. If f is also nonbottom, `strict_ne_bot_cases` says that
some shift either succeeds on I followed by BOT or dominates a B(n).
The first case contradicts f I BOT = BOT. In the second case the
conflict test forces f = B(n). Conversely each B(n) is fixed. BOT is
fixed since it maps below both B(0) and B(1), whose only common lower
bound is BOT.

For equality with the specified supremum, the program itself qualifies
because it fixes all B(n). Every candidate g in that supremum maps each
of the program's fixed points below itself, including BOT by the same
common lower bound argument. Monotonicity then bounds g pointwise by
the program.

```sh
lake build Hstar.Pomagma.AntichainCast
lake env leanchecker Hstar.Pomagma.SamplingOrder Hstar.Pomagma.BotAdjoint
lake env leanchecker Hstar.Pomagma.AntichainTest Hstar.Pomagma.AntichainCast
```

## Compiling P with a known bound

For arbitrary completed F and a closure C, compute

```text
y_0     = C x
y_{i+1} = C (y_i ⊔ F y_i).
```

Every step increases weakly and stays in the range of C. Every iterate
lies below P C F x by least-closure induction. If a step leaves y fixed,
then x ≤ y and both C y and F y lie below y, so P C F x ≤ y. Thus
**n rounds suffice if no chain in the range has n+1 strict increases**.
In particular a list covering the range with n+1 entries suffices.

[CompletedBoundedIntersection](../Hstar/Pomagma/CompletedBoundedIntersection.lean)
proves `intersection_of_height` and `intersection_of_card`.
For closed operands, `intersectionTerm c f n` generates a finite SKJ
term by prepending n copies of C ∘ (I ⊔ F) to C.
`intersectionTerm_correct` proves exact denotation under a range bound.
This counts rounds, not reductions inside the operands. The caller
supplies the bound. There is no test here for finiteness of arbitrary C.

## Counting comparisons instead of inhabitants

[CompletedClosureTable](../Hstar/Pomagma/CompletedClosureTable.lean)
proves `intersection_of_table`. Suppose each output u of a closure is
represented by a subset T(u) of a finite set of tests and

```text
u ≤ v  iff  T(v) ⊆ T(u).
```

Every strict increase removes at least one test. The number of tests
bounds the rounds needed to intersect this closure with any F.

| Base for intersection | Tests belonging to T(u) | Sufficient rounds |
|---|---|---|
| P C | non-TOP C outputs z with u z = z | number of non-TOP C outputs |
| D → E | D outputs x and non-TOP E outputs z with u x ≤ z | domain size times number of non-TOP E outputs |

For P C, every output is a closure above C. If v fixes z, any smaller
closure fixes it as well. Conversely take z = v x. This is a C output,
and if u fixes it then u x ≤ u z = v x. TOP is automatic.
See `fixedTable_order`, `curried_card` and `curried_intersection_rounds`.
With m non-TOP outputs, P C has at most 2^m inhabitants but m rounds
suffice.

For arrows, both functions factor through the domain cast. At each cast
input x take z = v x unless that is TOP, when the comparison is trivial.
See `comp_le_iff_range`, `arrow_table_order` and `arrow_intersection_rounds`.
For example, a domain of size 10 and codomain of size 4 require at most
30 rounds even though there are 4^10 possible unconstrained tables.
The order tests are mathematical characterizations. Deciding the
individual comparisons still requires an implementation or certificates.

## Review

```sh
lake build
lake test
for m in CompletedFiniteClosure CompletedMaximum CompletedBoundedIntersection CompletedClosureTable
do
  LEAN_NUM_THREADS=3 lake env leanchecker --fresh Hstar.Pomagma.$m
done
```
