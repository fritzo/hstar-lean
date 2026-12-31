# Recovering order tests inside the proof calculus

The existing annihilator request proves existence of a greatest
vanishing test for every first-order definable collection, with arbitrary
parameters. It also proves existence of the [principal order
tests](sparse-duality.md) used by dependent products. The results
`Collection.collect` and `Collection.program_names` end in
`Work.Proves` on closed terms. Neither assumes a new comprehension
principle or a uniform program for principal names.

## The background

The target `Collection.theory b` comprises the annihilator core
(`b` selects its wiring variant), the two equations in `wiring`, the
ordered program equations, `Observed.extra` (extensionality, detector
and closure equations), and the two-valued detector statement. The
latter says `DIV x = TOP` exactly when `x ≠ BOT`, where `BOT` and
`TOP` are the least and greatest programs. This theory omits the
additional recursion induction assertion used by some earlier
conservativity proofs. `Collection.sound` checks it in the completion.
No claim about independence or minimality of these assumptions is needed.

## The derivation

For a formula `Q` with parameters, the core alone proves the request

```
∃ p, ∀ f, p f = BOT  iff  ∀ x, Q x → f x = BOT.
```

This is `Collection.proof`. The renaming under two extra bound
variables in `Collection.read` aligns its first-order expression with
the original clause. The same core supplies `Collection.separation_proof`.
For a nonconstant test `t` with different values on the two extremes,
equal composites `t ∘ E x = t ∘ E y` force `x = y`. Here `E x f = f x`
and `∘` denotes composition.

Use `t = DIV`. Elements with the same vanishing tests are equal.
If every test vanishing at `x` also vanishes at `y`, apply this
hypothesis to `z ↦ f (x ⊔ z)` where `⊔` is join. Thus `x ⊔ y`
and `x` have the same vanishing tests. This proves `y ≤ x`.
The converse uses monotonicity. Applying the request to the collection
of tests vanishing at `x` now gives the order test
`N x y = DIV (p (E y))`, zero precisely for `y ≤ x`.

For an arbitrary definable collection first request `p` as above.
Request again for the collection of programs `f` with `p f = BOT`,
obtaining `q`. Set `g x = DIV (q (E x))`. Then

```
f ≤ g   iff   f vanishes on Q.
```

Indeed `g` vanishes on the collection, and where any qualifying test
is nonzero, `g` is top. This also gives `DIV ∘ p = N g` extensionally.
The proof only needs the second collection to be definable from the
first witness. The equivalence of witness existence and greatest-test
existence (`Interp.equivalent`) works for arbitrary external predicates
on an interpreted algebra, conditional on either witness existing.

## Scope and review

The Horn conclusions use the existing first-order completeness
argument. They establish provability without exhibiting short traces
or ensuring that witnesses have individual finite names. Contrast the
[semantic construction](observer-collections.md) by an external
infimum of singleton codes.

The theorem names above are relative to
`Hstar.Observation.Completion.Reflection.FirstOrder`, with `Interp`
inside `Collection`. Run `lake build Hstar.Oracle.InternalCollection`.
