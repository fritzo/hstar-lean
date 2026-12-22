# Join degrees and finite witnesses for polynomial casts

When can a computation discard all but a few alternatives of a join?
There are two distinct questions. A failed comparison may have a small
witness that depends on the comparison. Reproducing the entire value
requires a single selection that works for all observations at once.

Here `R` is the raw Church polynomial cast with m constructors of
arities a(i). Each payload slot can hold any concrete H* behavior.
Write `A g` for the action of A on a callback g. For a finite set t of
admissible pairs, write `g[t]` for the join of `g r s` over (r,s) in t.
Each instance retains both fields of the same pair.

| Question | All constructors nullary | At least one payload slot |
|---|---|---|
| Least k bounding the degree of every `f ∘ R` | max(1,m) | One fixed f has no finite degree after R |
| Does every g admit finite t with `R (A g) = R (g[t])`? | Yes, at most max(1,m) pairs | One fixed g defeats every finite t |

The exact classifications are
[Polynomial.uniform_degree_iff](../Hstar/Polynomial/DegreeBounds.lean)
and [Polynomial.finite_witness_iff](../Hstar/Polynomial/FiniteWitness.lean).
The first bound is sharp over arbitrary finite inputs and consumers.
The minimum uniform number of **A instances** in the second row is a
separate question. Every raw cast itself preserves joins, including the
casts with payloads.

## Computing degree bounds

The [degree definition](../Hstar/JoinDegree.lean) says `JoinDegree k f`
when, for every finite S and bound z,

```text
f (join S) ≰ z  implies  ∃ U ⊆ S, |U| ≤ k and f (join U) ≰ z.
```

The empty join is BOT. The rules below use upper bounds on degrees.
See [JoinDegreeCalculus](../Hstar/JoinDegreeCalculus.lean) in
`Hstar.Observation.Behavior.JoinDegree`.

| Expression | Sufficient degree | Hypotheses | Lemma |
|---|---:|---|---|
| constant | 0 | also necessary for degree zero | `zero_iff` |
| f ⊔ g | max(k,l) | f has degree k, g has degree l | `sup` |
| f ∘ g | k l | same | `comp` |
| S f g | k + d l | also every f y has degree d | `subs` |
| V f | 1 | f preserves joins | `closure_one` |
| f ∘ g | exactly the same bounds as f | g strict, additive and surjective | `comp_surjective_iff` |

For composition, first express g on the full input as the join of its
outputs on subfamilies of size at most l. The definition applied to that
join as the proposed bound proves the hard inequality. The outer f can
then select k of those subfamilies. Take their union. The lemma `indexed`
retains actual input indices even when different subfamilies produce
equal behaviors.

For S, hold the argument fixed and use additivity in function position
to select k alternatives for f. With this smaller function fixed, the
composition rule selects d l alternatives for its argument. The union
works even when the two uses share alternatives. For V, the join of
the two independently saturated outputs is already prefixed under f.
This uses leastness for the corrected recursion `V f x = μy. x ⊔ f y`.

### A finite witness for each failed bound

`of_cover` lifts a degree bound to an arbitrary indexed trace cover.
Every successful observation in a context uses a finite join of covering
values by directed finite-observation continuity. Apply the finite degree
bound to that join. In particular, `aConstructor_iff` gives

```text
f (A g) ≤ z  iff  ∀ finite t of size ≤ k, f (g[t]) ≤ z
```

whenever f has degree k. For every polynomial signature, the same k
works with `f ∘ R` by composition and `Polynomial.raw_preservesJoin`.
Thus even with unrestricted payloads, a consumer certificate can bound
the number of pair instances needed to disprove a comparison. The
identities of those pairs, reduction cost and stack length remain unbounded.

## One selection for all observations

For a nullary signature, the proper cast outputs correspond to subsets of
the m tags. If some member of a nonempty exact trace cover casts to TOP,
select it. Otherwise choose one member carrying each tag that occurs.
Preservation of joins and trace coverage transfer the resulting upper
bound to the entire input. The selected values lie below that input,
giving equality. This is [nullary_cover](../Hstar/Polynomial/JoinDegree.lean).
Applying it to the admissible callback family gives `nullary_aConstructor`.
The empty signature needs the separate allowance of one for TOP.

To see sharpness on arbitrary inputs, take one alternative per tag.
`gate i` applies a value to handlers returning I for i and BOT otherwise.
`requireTags` threads TOP through all these gates. The result is TOP
exactly when every requested tag is present. For m positive, removing
any alternative can therefore change one successful observation to failure.

## Two ways unrestricted payloads defeat compression

**An unbounded consumer.** Consider the fixed program

```text
runPair x = (x K) (x F)
```

For any positive n, give it the join of n Church pairs, each containing
the same test requiring all n tags and a different single tag. Projecting
the first field gives that test on every nonempty subfamily. Projecting
the second gives the selected tag set. Success needs all n alternatives.
Both projections preserve joins. This proves `runPair_unbounded` and
explains why the extra hypothesis in the S rule matters.

In any constructor with a payload slot, put an arbitrary behavior in its
last field and fill earlier fields with BOT. A handler that returns its
last argument recovers that behavior. This projection after R is strict,
additive and surjective. Choosing preimages of each input separately
reflects every degree bound, as proved in `payload_degree_iff`. Thus a
single consumer after R has unbounded degree.

**No finite selection for A.** The second counterexample uses a different
argument. Given finitely many admissible pairs, test them with

```text
widthProbe n r s = r ((s BOT) BOT ... BOT)    -- n trailing BOTs
```

If s BOT is TOP, admissibility forces r TOP to be BOT. Otherwise some
finite stack of BOTs kills s BOT by
[ne_top_iff_killed](../Hstar/ConjunctionBounds.lean), and longer stacks
still kill it. Admissible retractions are strict. Choose a common positive
n beyond the finitely many thresholds. Every selected pair returns BOT.

The [field-storing section](../Hstar/A/BindFieldBoxes.lean)
`pack n x = λa₁ ... aₙ k. k x a₁ ... aₙ` survives the n BOTs with its
selector still pending. Its exact decoder starts with TOP, so the probe
returns TOP on this pair. Thus `aConstructor_no_finite` separates A from
the proposed finite join with a single argument. The threshold proof is
existential and uses no timeout assumption.

Now choose a callback storing the Church pair itself in a payload field.
Reading that field after casting the full result bounds A from above.
Reading it after casting any finite selection gives exactly the selected
finite join of pairs. The width probe separates them. This proves
`payload_no_finite` without distributing a nonlinear constructor over a join.

For the full A family, [one exact pair](sampling-a.md) suffices in
the nullary case. With a payload even individual comparisons after an
arbitrary consumer can require multiple instances.

See [Typed selections](typed-selections.md) for exact algebraic casts,
higher-order application and recursive lists.

## Review

```sh
lake build Hstar.Polynomial.FiniteWitness
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Polynomial.FiniteWitness
lake test
```

The fresh replay includes the other three modules. See the pinned
[statements and axiom lists](../Test/Headlines.lean).
