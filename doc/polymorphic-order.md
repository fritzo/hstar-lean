# What a polymorphic endomorphism can do

A program that maps every observer type into itself must decrease
information on every valid input. In fact all such programs have a
**greatest raw inhabitant**, a single explicit finite program.
There is no least raw inhabitant. These facts make the type a useful
test of how to interpret dependent functions.

## The observation

Write `r` for an observer code, `I` for identity, `K` for constant
functions, `BOT` and `TOP` for the two extremes, `E x f = f x` for
evaluation and `∘` for composition. Write `U` for the [observer
classifier](observer-universe.md) and `At r x` for the condition that
`r g x ≤ g x` for all observers `g`. A code is a fixed point of `U`.

The external type of interest is `Π r : codes, El r → El r`. Here
`Π` denotes dependent function space and `El` decodes a code as a type.
For any endomorphism `f` of this polymorphic type,

```
At r x     implies     f r x ≤ x
f ≤ maximum
maximum = E I ∘ U
```

Indeed `r ≤ single x` by the [singleton criterion](observer-collections.md).
Hence `f r x ≤ f (single x) x = x`. This argument even works when
`r` is a raw transformer. The [restriction law](restriction-principle.md)
now gives the second line. On every code and valid input `maximum r x = x`.

`export_bound` derives the native program inequality from the **formal
typing judgment**. It uses arbitrary interpretations of the four program
laws and the arithmetic background. The largest program need not be
equal to the usual identity in raw program equality. The equality
`maximum_id` is at the polymorphic type.

## Why the opposite bound fails

The term `minimum r x = r I BOT` returns the least member of any
nonempty type. Consider it alongside `K I`, which simply returns `x`.
If an inhabitant `h` were below both programs, specialize it to the
type of elements above `z`, using precomposition by `y ↦ z ⊔ y`.
The resulting binary program would lie below both arguments. It
therefore vanishes at the two crossed extremes and must be bottom.
On the type containing just `TOP` it must return `TOP`, a contradiction.

Thus the collection of raw inhabitants cannot itself be an observer
type. Every nonempty such type has a least element. This observation
concerns the raw order. The return of the least member really does
give a lower bound **on valid arguments**.

## Which types can we check?

`Family.Observer.el` tests a term at an observer code by comparing
evaluation before and after the transformer. Equality in this family
is program equality on members. The universe code is precomposition
by `U`. It belongs to itself and includes the empty type, and
`no_choice` rules out a uniform element of every code. No closure
under arbitrary dependent products of codes is assumed.

`TypeExpr` allows observer fibers, dependent functions with observer
inputs, dependent pairs, identity types and substitution. Each
comparison in the empty context compiles into **one** native program
equation. Under a binder, restrict both result observations by the
input code rather than enumerating the inputs. The comparison works
on arbitrary raw expressions. Formation is separate. `poly_well` and
`poly_id` check formation and the identity example. The two-way
bridge is conservative under arbitrary extensions of the base.

## Review

The names above are relative to
`Hstar.Observation.Completion.Reflection.FirstOrder.Family.Observer`.
See `TypeExpr.native`, `TypeExpr.conservative`, `TypeExpr.replay`,
`maximum_iff`, `Concrete.greatest` and `Concrete.not_observer`.
Run `lake build Hstar.Oracle.FamilyPolyLimit Hstar.Oracle.FamilyObserverSyntax`.
