# Unique fixed points as an induction principle

One unary property of programs tests well-foundedness and gives
equations for recursive programs. For a graph on any presented datatype,
uniqueness for one particular program implies uniqueness for every
recursion body that can read only along the graph. The converse has a
fixed witness. The [finite set example](program-sets.md) uses this to
check an equality algorithm, including on arbitrary second arguments.

All claims here concern the [completion](completed-observations.md).
The rules are candidate semantic shortcuts. They have not been added
to the [unary proof calculus](unary-reflection.md) or timed in saturation.

## A unary property with useful eliminations

Uniqueness permits fixed point fusion without a strictness premise.
Write `f x` for application, `f ∘ g` for composition, `≤` for
observational order, `⊔` for join, and `BOT` and `TOP` for the least
and greatest programs. The identity is `I`, the constant program at
`a` is `K a`, and `Y f` is the least fixed point of `f`.
The closure `V f x` is the least `y` above `x` with `f y ≤ y`.

[UniqueFix](../Hstar/Oracle/UniqueFix.lean) defines `UniqueFix f` by
the first rule below. Here and below variables range over all completed
programs and a comma separates Horn premises.

```text
UniqueFix f, x ≤ f x, f y ≤ y     => x ≤ y
UniqueFix f, x ≤ f x              => x ≤ Y f
UniqueFix g, h ∘ f ≤ g ∘ h        => h (Y f) ≤ Y g
UniqueFix g, h ∘ f = g ∘ h        => h (Y f) = Y g
UniqueFix f, g ∘ f = f ∘ g        => g (Y f) = Y f
UniqueFix f, UniqueFix g, g ∘ f = f ∘ g  => Y f = Y g
```

The definition really means exactly one solution of `f x = x`
(`UniqueFix.iff_fixed`). For the harder implication, every `x ≤ f x`
extends to a fixed point `V f x`. The commutation rule also characterizes
uniqueness. Specialize `g` to the constant at any proposed solution.

Several introduction rules involve only existing operations.

```text
                                  => UniqueFix (K a)
UniqueFix (f ∘ g)                 => UniqueFix (g ∘ f)
UniqueFix f                       => UniqueFix (f ∘ f)
UniqueFix (f ∘ f)                 => UniqueFix f
UniqueFix f, g ∘ f = f ∘ g        => UniqueFix (f ∘ g)
UniqueFix g, f ≤ g, Y g ≤ Y f     => UniqueFix f
UniqueFix f, f BOT = BOT          => f = BOT
```

Only one factor needs uniqueness in the commuting product rule
([UniqueFix.compose](../Hstar/Oracle/UniqueSeed.lean)). The last rule
uses a special feature of this model. Every nonbottom strict program
fixes both extremes. See [UniqueLimits](../Hstar/Oracle/UniqueLimits.lean).
A normalized predicate program may send `BOT` to a nonbottom program
representing the full carrier.

## Connection to projections

The choice of projection can itself encode the fixed point problem.
For an idempotent program `P`, write `D = P ∘ f ∘ P`.
[Projection totality](projection-algebra.md) says every postfixed
point of the normalized operator lies below the base `P BOT`.
[UniqueProjection](../Hstar/Oracle/UniqueProjection.lean) proves both

```text
Total(P, f)  iff  UniqueFix D and D BOT = P BOT
UniqueFix f  iff  Total(V f, f).
```

Indeed `V f BOT = Y f` and `V f (f (V f x)) = f (V f x)`.
In particular inserting `V f` on either side of `f` preserves and
reflects uniqueness. These are semantic equivalences, so totality
need not be stored as a new binary relation.

## Where joins change the answer

A recursive input can be restored by another program at each step.
Define `Seeded f` by the rule that `x ≤ y ⊔ f x` and `f y ≤ y`
imply `x ≤ y`. Equivalently every `K a ⊔ f` has a unique fixed point.
[UniqueSeed](../Hstar/Oracle/UniqueSeed.lean) and
[SeededJoin](../Hstar/Oracle/SeededJoin.lean) prove

```text
Seeded f                                => UniqueFix f
Seeded f                                => Seeded (K a ⊔ f)
UniqueFix (f ⊔ g)                       => UniqueFix (V f ∘ g)
Seeded f, UniqueFix (V f ∘ g)           => UniqueFix (f ⊔ g)
Seeded f, UniqueFix g, f ∘ g ≤ g ∘ f     => UniqueFix (f ⊔ g)
Seeded f, UniqueFix g, f ∘ g ≤ g ∘ V (f ⊔ g)  => UniqueFix (f ⊔ g)
```

The implication from uniqueness of `V f ∘ g` to uniqueness of the
join, quantified over all `g`, characterizes `Seeded f`. The last
rule produces a seeded conclusion if `g` is also seeded and `f`
preserves binary joins. Arbitrary programs need not preserve joins.

For a [finite counterexample](../Hstar/Oracle/UniqueLimits.lean),
let `hd` and `tl` be the two observations of a pair, and set

```text
f t = pair BOT ((hd t) (tl t))
a   = pair I BOT
b   = pair BOT TOP
g   = K a.
```

Two steps of `f` give the constant pair of bottoms. Both factors
have unique solutions and `f ∘ g ≤ g ∘ f`. Yet `a` is a prefixed
point of the join and `a ⊔ b` is a postfixed point outside it.
The constant supplies the identity in the first field, keeping
the second field alive.

## From a graph to all recursive programs

One recursion tests every body using a fixed graph of calls.
Let `A` be a [presented datatype](data-projections.md) with an
enumerator `d` and an equality test. The enumerator applies a callback
to each datum and takes the join of the results. The program `R`
given by `A.restrict` keeps all output values on data and orders its
results by comparison at those points alone.

Write `i → j` when the result at datum `i` may use the argument at
datum `j`. The hypothesis `A.Depends graph f` says that comparing
arguments at all such `j` suffices to compare the outputs at `i`.
No restriction is placed on the output type.
[UniqueRecursion](../Hstar/Oracle/UniqueRecursion.lean) proves that
well-founded calls give all of the following.

* `R ∘ f` is seeded.
* If `R (f x) = R x` then `R x = R (Y f)`.
* `Y (R ∘ f) = R (Y f)`. The restriction can move out of the loop.

The converse holds when a program realizes the predicate operation
that accepts a node exactly when every child is accepted. For that
one operation normalized at both ends, uniqueness, seeded uniqueness,
totality and well-foundedness coincide
([UniqueGraph](../Hstar/Oracle/UniqueGraph.lean)).
It is itself a local recursion after normalization. This gives the
converse for all local bodies in
[UniversalRecursion](../Hstar/Oracle/UniversalRecursion.lean).

## Two unary facts and one equation

The following variant removes both normalization programs from the graph
test. Let `DataEnum d` mean that `d` is the enumerator of some presented
datatype. Write `e i j` for a program guarding the result of a call from
`i` to `j`. A call is allowed exactly when this program differs from
`BOT`. Write `S a b x = a x (b x)` and define

```text
guard d p k    = d (S k p)
scan d e p i   = d (S (e i) p)
body d e f p i = f (guard d (S (e i) p)) i.
```

These are curried closed programs. The name `scan` here denotes
`DataEnum.scan`, distinct from the insertion tree scan.
The extra equation checks that every gate sends bottom to bottom
on the datatype. A nonbottom strict gate then sends `TOP` to `TOP`.
This is what allows a set of nodes with infinite paths to supply
a second solution. [UniqueRows](../Hstar/Oracle/UniqueRows.lean)
uses the full set of inaccessible nodes as a witness. The witness
can be a completed program.

```text
DataEnum d, d (scan d e BOT) = BOT, UniqueFix (scan d e)
    => UniqueFix (body d e f)
```

The stronger conclusion `Seeded (body d e f)` also holds.
[EnumRecursion](../Hstar/Oracle/EnumRecursion.lean) proves necessity
of the scanner test under the same equation. Take the fixed body
`collect q i = q (K I)`. Then `body d e collect = scan d e`.
[RouteRecursion](../Hstar/Oracle/RouteRecursion.lean) gives the
variant using the conversion `f ∘ R = f` instead of an inner guard.
[EnumRecursionTerms](../Hstar/Oracle/EnumRecursionTerms.lean) proves
the finite syntax for both programs on arbitrary completed arguments.
The premise `DataEnum` has constructors for singletons, products,
sums and trees. [SetRecursion](../Hstar/Oracle/SetRecursion.lean)
adds hereditarily finite sets and discharges the graph premises for
membership.

In particular, write `sets d` for `Insertion.universeEnum d` and
`member` for its membership program, with the containing set first.
This gives the following specialized Horn consequences.

```text
DataEnum d => DataEnum (sets d)
DataEnum d => UniqueFix (body (sets d) member f)
```

The first can feed the same rule again. The second can be used with
fusion, so a comparison of two implementations can produce an equation
between their recursive results. All multi-argument expressions here
are shorthand for ordinary applications of programs.

For forward search, the body variable occurs only in the head of the
displayed rule. The scanner is shared across bodies but this still
leaves a potential large join over the application graph. A useful
first comparison would keep just `UniqueFix` and its small algebraic
rules, then add the datatype rules and compare newly resolved
equalities on the same input distribution. Measure actual saturation
over all application nodes, including class mergers, time and memory.

## Which facts require reflection?

One rank of reflection suffices for both uniqueness predicates.
[UniqueQuery](../Hstar/Oracle/UniqueQuery.lean) compiles failure to
one equation on a witness pair `(x,p)`. It simultaneously asks for
`f x = x`, `p x = TOP` and `p (Y f) = BOT`. For seeded uniqueness
an extra input supplies the seed. The negative judgment `NoRoot`
says the equation has no solution.

On streams over a discrete Polish alphabet with separated symbols,
[UniqueStreams](../Hstar/Oracle/UniqueStreams.lean) proves that each
predicate captures exactly the coanalytic properties, meaning those
whose complements are analytic. An analytic set here is a projection of
a closed set with an additional stream witness. One completed family of
programs works for both tests on every name of each stream. This uses
the [open graph construction](inductive-reflection.md) and arbitrary
completed parameters. A uniform finite translation of arbitrary
equation exclusion into uniqueness remains open. Neither predicate
nor its negation admits a single uniform program order test.

On the older numerical predicate projection, we can drop `Seeded`
from the vocabulary even when rows may always fail.
[UniqueKernel](../Hstar/Oracle/UniqueKernel.lean) proves that on a
normalized step, seeded uniqueness and bare uniqueness both say
that the least and greatest fixed sets coincide. The reason is
preservation of binary intersections by the set operator `F`. If
`U` is contained in its image and `U ∩ F X` is contained in `X`,
then the union of the complement of `U` with `X` is closed under
`F`. The theorem
`Kernel.unique_quasi` extends the corresponding commutation rule
to this setting. This is a statement about expressiveness and
semantic algebra. It supplies no new comprehension schema.

## Review

The modules and their pinned theorem statements can be checked locally.

```sh
lake build Hstar.Oracle.UniqueKernel Hstar.Oracle.UniqueStreams Hstar.Oracle.EnumRecursionTerms
lake env leanchecker Hstar.Oracle.UniqueStreams Hstar.Oracle.UniversalRecursion
lake test
```
