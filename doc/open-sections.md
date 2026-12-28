# Uniform Horn discharge on a principal ideal

A conclusion can be a constant function and a pending premise can be
a Church pair. This removes both clause tags from the
[ground calculus](open-kernel.md). Two rules on one unary predicate
then propagate whole families of clauses over a shared argument.
`Power.section_translation` interprets full second-order arithmetic in
every predicate closed under these rules and seeds on the observation
completion. `Sections.checked` supplies such a predicate and
`Power.section_sound` proves truth of the translated sentences in it.

The arithmetic content still comes from the 61 choices of
`Ground.Label`. The arithmetic atoms retain their original representation.
The improvement concerns inference and the representation of clauses.
There is no estimate here for the size of a saturated database.

## The two rules

Write `u ≤ v` for observational order, `I` for identity, `K x` for
the constant function returning `x`, and `f ∘ g` for composition.
Write `⟨x,y⟩` for the function taking a consumer `c` to `c x y`.
Let `A` be the supremum of pairs with `r ∘ s ≤ I`. Let
`[f,g] t = ⟨f t,g t⟩`. In combinatory notation this is
`S (PAIR ∘ f) g`, where `S a b t = a t (b t)` and `PAIR x y = ⟨x,y⟩`.

```text
H f     g A ≤ A                  H (K ∘ f)     H [f,g]
---------------                  ---------------------
H (f ∘ g)                        H g
```

The facts are `H (seed l)` for each label `l` and the order fact
`H (K ∘ K)`. The latter is useful for the order interpretation and
unused in the arithmetic translation.

A clause with premises `a,b` and conclusion `v` is represented by
`⟨a,⟨b,K v⟩⟩`. Any pair returns `w` on the probe `K (K w)`. A constant
returns the same value for every probe. Two distinct probes therefore
separate these constructors on the entire completion, including partial
arguments. A clause of arity `n` now uses `n` pairs and one constant
application where the old packet used `2n + 1` pairs and two tag names.
This counts constructors before sharing.

## The bound has logical content

The model reads `H f` as validity of `f t` at every `t ≤ A`. Validity
means that every decoding as a clause preserves truth of its premises.
A value with no decoding passes this test vacuously. The cut rule is
safe even then, since any decoding of its result extends to a decoding
of its second premise. No test for being a clause is needed at runtime.

Arithmetic atoms are pairs. This leaves constants available as atoms,
with `K x` interpreted as `x ≤ A`. The model thus validates

```text
H (K ∘ (K ∘ g))     iff    g A ≤ A
H (K (K (K ⟨r,s⟩))) iff    r ∘ s ≤ I.
```

The first equivalence uses monotonicity and testing at the maximum
argument. The second uses the pair characterization of `A`. Neither
requires the projections of an arbitrary value below `A` to form
an admissible pair. The equivalences are semantic. The reverse passage
from a judgment to an order fact would be an extra inference rule.

There is also a conditional reindexing rule (`Sections.conditional`).
From `H f` infer `H [K ∘ g, f ∘ g]` for any `g`. At argument `t` the
pending atom is exactly the missing hypothesis `g t ≤ A`. This rule
is optional. It could generate considerably more terms than the guarded
rule.

Write `V g x` for the least `y ≥ x` with `g y ≤ y`, and
`P f g = V (f ⊔ g)`, using pointwise join. The guard is equivalent
to `V g A = A`. The guard for `P f g` is the conjunction of the two
individual guards (`Sections.intersection_guard`). Thus a single
substitution can use the least extension closed under both operations.
This argument uses joins of substitutions. It assumes no closure of
valid clauses under join.

## What the arithmetic proof uses

The proof needs only a bound containing every `⟨BOT,x⟩`, where `BOT`
is the least element. Both `A` and the supremum of pairs `⟨h,x⟩`
satisfying `h x = BOT` meet that requirement. A seed reads two parameters
from the second field of its argument. For any functions `x,y`, the
substitution sending `t` to `⟨BOT,⟨x t,y t⟩⟩` passes the guard.
`Sections.Closed.uniform` instantiates every label this way.
`Sections.Closed.shift` derives formation of a shifted expression
uniformly before choosing its argument. Constant substitutions recover
all ground instances in `Sections.Closed.expand`.

`Sections.finite_seed` proves existence of a pure finite combinatory
representative for every seed. The translation works modulo equations
on the completion. It does not establish that a particular finite set
of rewrite rules finds every required equality. The syntactic lower
bound for the ground calculus remains in `OpenCompact`.

## Verification

Run `lake build Hstar.Oracle.OpenSections` and then
`lake env leanchecker Hstar.Oracle.OpenSections` to replay the module.
The namespace of the inference lemmas is
`Hstar.Observation.Completion.Cut.Sections`.
