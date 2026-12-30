# Guarded induction from a closure law

One rank-zero sequent, one rule for comparing predicates and six closed
program equations replace the quantified induction fact in the
[formation calculus](formation-equations.md). The sequent works for
every operator. The coverage equation carries the data-specific content
of induction.

The [ground presentation](ground-arithmetic.md) keeps just three of
the six equations in this argument. It also replaces the background
conversions by a finite equational basis.

[Seeded.hierarchy_source](../Hstar/Oracle/SeededTarget.lean) translates
every proof in the [arithmetic source](source-arithmetic.md) and checks
truth at every assignment for every derived target. It works for any
finite label of the power set example. Lean names below are relative to
`Hstar.Observation.Completion.Reflection` unless specified otherwise.

## Two principles

The rule keeps the entire old environment while abstracting one fresh
datum. Write `D` for the data domain, `BOT` and `TOP` for least and
greatest behavior, `≤` for observation order, `+` for join and `∘` for
composition. Juxtaposition denotes application. `DIV` sends `BOT` to
`BOT` and every other value to `TOP`. Let `P` be the
[pointwise restriction](pointwise-restrictions.md) to `D` and set
`N p = P (DIV ∘ p)`. Thus `N q ≤ N p` exactly when every zero of `p`
in `D` is a zero of `q`.

A sequent `h |- b` asserts that every environment satisfying `h`
satisfies `b`. The programs `f` and `g` take the old environment `e`
to predicates. In the premise, `x` and `e` are the two projections of
the new environment. The assumption `h` can have any rank.

```text
h(e) and D(x) and f e x = BOT  |-  g e x = BOT
------------------------------------------------
h(e)                           |-  N (g e) ≤ N (f e)
```

[Seeded.compare_iff](../Hstar/Oracle/SeededSound.lean) proves semantic
equivalence of the premise and conclusion. The calculus uses the forward
direction. Writing `a ≤ b` as `a + b = b` keeps the output at rank zero.

The initial sequent uses projections `u,w` of a single environment.
Scott closure `V u w` is the least `y` satisfying `w ≤ y` and `u y ≤ y`.

```text
u w ≤ w  |-  V u w = w
```

Both sides have rank zero. The sequent can be pulled back along any
pair of programs. [Sequent.Guarded.Induction.fuse](../Hstar/Oracle/SeededLogic.lean)
also gives a combined rule. Under the conversion
`u e (N (f e)) = N (g e)` as functions of `e`, the same premise
directly gives `h(e) |- V (u e) (N (f e)) = N (f e)`.
`seeded_of_fused` suffices for induction in the abstract logic.

## The six equations

Three equations govern the data and three govern ordinary operations.
For seed `z`, successor `s`, identity `I`, evaluation `CI x p = p x`
and constant functions `K x y = x`, define

```text
F p = p ∘ s       T = N ∘ F       H p = V T (N p) z
```

Let `L` be the diagonal test of the [formation equations](formation-equations.md),
so `D(x)` means `L x = CI x` and `L x p = P p x` in the model.
[Seeded.Equation](../Hstar/Oracle/SeededTerms.lean) takes these six
equalities of programs. Free arguments on a line are projections of
one environment, with no variable in the closed conversion itself.

```text
T ∘ N           = T
N p z           = DIV (p z)
L x p           ≤ L x (K (DIV (H p)))
DIV ∘ (K BOT)   = K BOT
I x + BOT       = I x
CI x p          = p x
```

Take `e = p`. Assume `p z = BOT` and that zeros on data persist under
successor. The comparison rule with `f = I` and `g = F` yields
`T p ≤ N p`. The first equation and the closure law give
`V T (N p) = N p`. At the seed, the second equation gives `H p = BOT`.
On data the third gives `p x ≤ BOT`. This is the syntactic proof
[Sequent.Guarded.Induction.seeded](../Hstar/Oracle/SeededLogic.lean).
Dropping the assumption from the comparison would imply `T ≤ N`.
[Seeded.not_unconditional](../Hstar/Oracle/SeededSound.lean) refutes
that inequality with a predicate whose only data zero is the seed.

## Scope and cost

The data-specific comparison expresses coverage. In the completion,
[Normalizes.covers_iff_inducts](../Hstar/Oracle/SeededCoverage.lean)
works for any family of points including the seed and any predicate
operator `F` for which `N ∘ F ∘ N = N ∘ F`. Here `N` must preserve
zeros on the points and reflect reverse inclusion of zero sets exactly
as order. Coverage says that `H p = BOT` forces `p` to vanish on every
point. It is equivalent to zero-set induction with step
`p x = BOT` implies `F p x = BOT`. For the finite programs,
`Seeded.cover_iff_inducts` identifies the third equation with this
principle. Its model proof uses induction on the generated orbit in Lean.

The [unary calculus](../Hstar/Oracle/SeededUnary.lean) has four rank
clauses, twelve common proof clauses, one comparison clause and one
closure fact, giving **18 clauses**. The comparison uses one product
check. [Seeded.Rules.replaceInduction](../Hstar/Oracle/SeededProof.lean)
replays the old induction fact. `Seeded.Proof.decode` checks all derived
keys, assuming the two orbit conditions and soundness of any ambient
equations. These hypotheses are discharged for `hierarchy_source`.

The separate conversion budget for that example is **33** in addition
to congruence. It includes the [18 conversions](finite-sequents.md#equation-budget)
on the tag alphabet, [four local conversions](guarded-arithmetic.md),
[two evaluation schemata](../Hstar/Oracle/FeedbackImport.lean), three
formation equations and the six equations above. This is a fixed
calculus. The results give no converse proof translation or comparison
of search costs.

The [combined rule](../Hstar/Oracle/SeededFused.lean) gives an
alternative with **17 clauses** and the same conversions. Its one extra
premise is equality of programs in the existing quotient. There is no
initial induction or closure sequent. `Seeded.Fused.Proof.embed`
translates all its derivations into the separate-rule calculus, and
`Seeded.Fused.hierarchy_source` retains translation and truth. The
reverse embedding is open.

```sh
lake build Hstar.Oracle.SeededFused
lake env leanchecker Hstar.Oracle.SeededLogic Hstar.Oracle.SeededCoverage Hstar.Oracle.SeededTerms
lake env leanchecker Hstar.Oracle.SeededSound Hstar.Oracle.SeededUnary Hstar.Oracle.SeededProof Hstar.Oracle.SeededTarget Hstar.Oracle.SeededFused
```
