# Three-valued tests from composition alone

The three outcomes of a semipredicate are exactly the postfixed points
of composition. No test constant is needed to state this in the program
order. There is also an explicit left adjoint to composition, and its
Scott closure is the three-valued cast.

## The short rules

Use `B p f x = p (f x)` for composition, `p ∘ q = B p q`,
`I` for identity and `BOT` and `TOP` for the least and greatest
elements. All these equivalences hold throughout the completed
observation order `≤` and on ordinary behaviors.

```
p ≤ B p      iff  p = B p      iff  p is one of BOT, I, TOP
t ≤ B ∘ t    iff  t = B ∘ t    iff  every t x is one of BOT, I, TOP
```

In particular, a single edge of positive order implies the reverse
edge in these patterns. A failed reverse edge rules out the forward
edge. The converse rule is unsound. The detector `DIV` that sends
every nonzero argument to `TOP` satisfies `B DIV ≤ DIV`, while
`DIV ≤ B DIV` fails at the arguments `I` and `BOT`.

This gives a one-variable condition for the
[restriction laws](dependent-tests.md). It recognizes a **test**.
For a specific input `x`, success still means `t x = I`. The comparison
has no implication that every type admits a test.

## Why the one direction works

Finite observations plus finite projections suffice even for
programs with no finite spelling.

1. Suppose `p ≤ B p`, so `p f x ≤ p (f x)`. Applied at `BOT`,
   this entails `p BOT TOP ≤ p BOT`. Any nonzero program reaches
   `TOP` after sufficiently many `TOP` arguments, by a finite
   convergence witness. Hence `p BOT` is either extreme.
2. In the upper case `p = TOP`. In the lower case induction along
   a finite list of arguments transfers success of `p f` to success
   of `f` on that list. This is precisely `p ≤ I`.
3. A map below identity is the supremum of its finite projections.
   These are built from zero, identity, finite joins and arrows.
   The output operation `out p x = p (K x) x` satisfies `out p ≤ p`
   by the original inequality. It takes a finite arrow projection
   to its codomain projection. Therefore if any nonzero finite
   projection is below `p`, peeling its output tree gives `I ≤ p`.
   Otherwise `p = BOT`.

Steps 1 and 2 are in `StackOrder` and `CompositionTest`. Step 3 in
`LaxTest` uses [finite projection density](../Hstar/Oracle/SamplingDeflation.lean).
There is a second proof of the equality case using only observations.
The inequality `B p ≤ p` implies `p = BOT` or `I ≤ p` by running
the stack argument in the other direction.

## The adjunction

A single finite term `L` collects outputs over a bound on application.
Write `K y` for the constant function at `y`, `J` for binary join
and `C f x y = f y x` for exchange. Let `Z` be the
[vanishing-pair binder](bounds-and-closures.md), implemented from the
admissible-pair combinator `A`. It joins the responses to all pairs
`a,x` such that `a x = BOT`, keeping the two fields together.

```
L q y = Z (q ∘ J (K y))
L     = B Z ∘ C B (B J K) ∘ B
```

Indeed, `L q y` is the supremum of `q f x` over all `f x ≤ y`.
For each `x`, the largest possible `f` is the join of `K y` and
the annihilator of `x` (zero below `x`, greatest elsewhere).
That annihilator is precisely the largest `a` seen by the binder
at `x`. There is no need to compute it uniformly.

```
L q ≤ p       iff  q ≤ B p
L ∘ q ≤ p     iff  q ≤ B ∘ p
L ∘ B = I           I ≤ B ∘ L
L q BOT = Z q
```

The earlier [output projection](../Hstar/Oracle/SamplingOutput.lean)
is recovered exactly when restricting this adjunction to inputs
`q ≤ I`, where `L q = out q`. This is a sufficient condition for
agreement.

The Scott closure `V f` sends each argument to the least prefixed
point above it. The adjunction gives `L p ≤ p` exactly when
`p ≤ B p`. Consequently the fixed points of `V L` are the three
test values, so the cast itself is determined.

```
SEMI = V L = V (J B L) = V B ∘ V L = V L ∘ V B
```

Thus the same three-valued type has a short order presentation and a
closure construction. The finite implementation uses `A` through `Z`.
Only the first presentation dispenses with both. The derivation makes
no assumption that a finite saturation run will materialize all the terms.

## Review

Names are relative to `Hstar.Observation.Completion.Dependent`.
Start with `composition_iff`, `Choice.rows`, `Choice.adjoint`,
`Choice.commute`, `Choice.collapse`, `Choice.short_semi`,
`reverse_fails` and `finite_rows`.

```sh
lake build Hstar.Oracle.CompositionKeys Hstar.Oracle.TestDirection Hstar.Oracle.CompositionClosure
lake env leanchecker Hstar.Oracle.StackOrder Hstar.Oracle.CompositionTest Hstar.Oracle.CompositionAdjoint Hstar.Oracle.CompositionClosure Hstar.Oracle.LaxTest Hstar.Oracle.CompositionKeys Hstar.Oracle.TestDirection
```
