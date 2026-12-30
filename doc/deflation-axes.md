# Forgetting the input or the output of a projection

Two finite programs preserve joins and composition below identity.
One extracts the input restriction and one the output restriction.
Applying both tests whether the argument is nonzero. This gives a
Boolean operation on a type for which the same operation on arbitrary
programs is [impossible](table-laws.md).
The [stream construction](mask-streams.md) uses this to obtain an
entire powerset as a type below identity.

## The two operations

Use `I x = x`, `K x y = x`, `B f g x = f (g x)`, `S f g x = f x (g x)`,
`C f x y = f y x` and `W f x = f x x`. Write `≤` for observation order,
`BOT` for its least element, `⊔` for join, `∘` for composition and
`V` for Scott closure. Juxtaposition is application. For `p ≤ I` use

```text
H       = V (B W ∘ C B (B K))
O       = C S I ∘ C B K
L       = B ∘ O
O p y   = p (K y) y
```

`H` gives the least [pointwise restriction](deflation-restrictions.md)
above `p` within this interval. `L p` is the least postcomposition
operator above `p`. More precisely `p ≤ B q` iff `O p ≤ q`, and
`p (K y) = K (O p y)`. For a single finite arrow
`p f x = b (f (a x))` with nonzero output projection `b`, the two
operations return `H p f x = f (a x)` and `L p f x = b (f x)`.

## Candidate algebraic rules

For either operation `F`, both `p` and `q` below identity suffice for
the following rules. The join equations hold without these bounds.

```text
p ≤ F p                  F p ≤ I
F (F p) = F p            F BOT = BOT
F (p ⊔ q) = F p ⊔ F q    F (p ∘ q) = F p ∘ F q
H (L p) = L (H p)        p ≠ BOT  =>  H (L p) = I
```

Composition is meet in this interval. Thus each operation is a nucleus,
a closure operator preserving finite meets. Their pointwise meet
`H p ∘ L p` is also a nucleus. The only simultaneous fixed points are
`BOT` and `I`. The nonzero premise can be written with the positive
equation `DIV p = TOP`, where `DIV` is the strict nonzero test and
`TOP` the greatest behavior.

For input restrictions the composition proof pairs up finite arrows
below the factors. Their composition has a nonzero output whenever
both outputs were nonzero, since both fix `TOP`. Thus no pairing is
lost when extracting inputs. The output calculation follows directly
by substituting a constant into each factor.

## Review

Lean names are in `Hstar.Observation.Completion.Samples.Deflation`.
See [meet, hull_comp, hull_sup](../Hstar/Oracle/SamplingNucleus.lean),
[constant, retain_le_iff, retain_comp, retain_sup](../Hstar/Oracle/SamplingOutput.lean)
and [out_hull, hull_retain, both, rectangle_fixed, rectangle_comp](../Hstar/Oracle/SamplingAxes.lean).

```sh
lake build Hstar.Oracle.SamplingAxes
lake env leanchecker Hstar.Oracle.SamplingNucleus Hstar.Oracle.SamplingOutput Hstar.Oracle.SamplingAxes
```
