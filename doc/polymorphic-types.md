# Removing V from concrete polymorphic types

The raw BOOOL cast is proved to be a closure in the concrete H* semantics.
Its V wrapper can be removed. MAAYBE, SUUM, and PROOD have verified raw
casts and rejection theorems, but their idempotence remains unproved.
The sibling Pomagma theory file has not been edited.

## BOOOL — proved

`Term.rawBoool` is exactly the finite term

```text
A (λr s f x y. r (f (s x) (s y))).
```

It uses the proved `Term.aConstructor`, rather than an assumed primitive
with stronger laws. `AApplications.lean::aConstructor_head_le_iff` derives
its supremum elimination rule from `Completion.aConstructor_eq_A`.

`Boool.lean` proves:

```text
rawBoool_range
rawBoool_fixed_iff
rawBoool_idempotent
rawBoool_preservesJoin
rawBoool_is_closure
closure_rawBoool
```

The range and fixed points are exactly BOT, K, F, J, and TOP. Here
`falseSelector = K I` denotes F. The last theorem states

```text
closure rawBoool = rawBoool.
```

Thus the justified Pomagma definition is

```text
EQUAL BOOOL ABIND r s FUN f FUN x FUN y APP r APP APP f APP s x APP s y
```

The proof has three main parts.

1. Diagonalization turns a Boolean transport into unary conjugation:
   `B[r,s] f x x = r ((λz. f z z) (s x))`. The diagonal is below I exactly
   when f is below J. SEMI therefore raises every f not below J to TOP in
   the raw Boolean cast.
2. `BinarySelectors.lean::selector_split` proves that every f below J has
   `f x y = f x BOT ⊔ f BOT y`. Both slices are deflations below I. The
   finite proof reflects eta comparison through a variable map that merges
   the two head variables while preserving singleton fibers at argument
   slots. Böhm density extends it to arbitrary definable f.
3. SEMI repairs each nonzero slice to I. The raw cast therefore contains K
   for a nonzero left slice and F for a nonzero right slice. When one slice
   is zero, the corresponding upper bound rules out that selector. This
   determines the whole five-element range, and hence idempotence.

The proof does not distribute an arbitrary retraction over a join.

## Payload-bearing casts — proved reductions

`AlgebraicCasts.lean` defines the remaining three raw casts and their
constructors. It proves their exact admissible-pair bounds, extensivity,
and the following erasure reductions:

| Raw cast T | Erasure E(f) z | Proper envelope H |
| --- | --- | --- |
| MAAYBE | `f z (K z)` | `K ⊔ INR TOP` |
| SUUM | `f (K z) (K z)` | `INL TOP ⊔ INR TOP` |
| PROOD | `f (K (K z))` | `PAIR TOP TOP` |

For each row:

- `E(f) ≤ I` iff `f ≤ H`.
- `E(T[r,s] f) = r ∘ E(f) ∘ s`.
- If `f` is not below H, the raw cast sends f to TOP.
- If `f ≤ H`, its raw cast is still below H.

The rejection theorem uses SEMI and is unconditional. It does not assume
a range classification for these types.

`MaaybeNatural`, `SuumNatural`, and `ProodNatural` express covariance in the
answer type before applying the retraction. For example:

```text
MaaybeNatural f := ∀ s x y,
  f (s x) (s ∘ y) ≤ s (f x y).
```

The appropriate constructors and BOT satisfy these properties, which are
closed under finite joins. Every value with the corresponding property is
fixed by the raw cast. This proves that all intended finite constructor
joins are already fixed, including joins with arbitrary definable payloads.

There is also a checked example of repairing a payload that depends on an
abstract argument:

```text
rawMaaybe (λx y. y x) = INR TOP.
```

This is `rawMaaybe_continuation`. Its proof uses
`AApplications.lean::le_of_exact_sections`: exact generated sections
approximate TOP in every finite context, with one shared witness for all
section occurrences. After result cancellation, that density replaces the
abstract argument occurring inside the payload by TOP.

## Remaining obligation

The envelope bound alone does not show that a raw cast's output is a
constructor join. The BOOOL slice argument has no direct payload analogue:
payloads can contain uses of the abstract constructor arguments and must
be normalized, as the continuation example demonstrates.

A sufficient remaining theorem for each row is that its raw cast of every
f below H satisfies the corresponding naturality property. Together with
the rejection theorem, extensivity at TOP, and the existing fixed-point
lemma, this would prove idempotence on all inputs and remove V.

One route is to prove that finite Böhm approximants below H can be rounded
to finite constructor joins inside one raw cast, then transfer their
directed observation cover through the outer transport. The existing
rigid substitution normalizer can erase payload slots; eta comparison can
check the residual answer spine. Constant-spine exact pairs can remove
finite eta cuts, and exact-section density can retain whole payload
observations. This route has not yet been formalized into a range theorem.

No wrapper removal is claimed for MAAYBE, SUUM, or PROOD.

## Review commands

```sh
lake build
lake env leanchecker Hstar.AlgebraicCasts
lake env leanchecker --fresh Hstar.AlgebraicCasts
lake env lean tmp/ConcreteTypeAxioms.lean
```

The inspected final statements depend only on `propext`, `Classical.choice`,
and `Quot.sound`. Kernel replay includes the raw Boolean closure and all
payload-cast reductions. The axiom inspection scratch file can be recreated
by importing `Hstar.AlgebraicCasts` and applying `#print axioms` to
`Hstar.Observation.Behavior.closure_rawBoool`, the three
`rawMaaybe_raise_of_not_le_envelope`/`rawSuum_raise_of_not_le_envelope`/
`rawProod_raise_of_not_le_envelope` theorems, and `rawMaaybe_continuation`.
