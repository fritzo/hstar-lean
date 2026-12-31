# Two operations on a type of finite lists

Finite lists inherit two different capabilities from their elements.
Both constructions use finite programs. Given an equation for membership,
we get an equation recognizing **exactly** the valid finite lists among
all completed programs. Given an observer for comparison on the element
type, we get one for all finite lists. The first construction also works
for functions from lists to lists when we can observe the input type.
The second construction then fails, even with arbitrary completed
constants, for inhabited element types.

## A checked fold

A single traversal can force a canonical finite spine. Use application by
juxtaposition. Let `I x = x`, `K x y = x`, `R x y = y`. A Scott list
takes two callbacks, one for each constructor.

```text
nil             = K
cons a t z h    = h a t
head t          = t K K
rest t          = t K R
tag t           = boolCast (t K (K (K R)))
fold z h t      = tag t z (h (head t) (fold z h (rest t)))
done            = fold I R
rebuild         = fold K cons
```

The recursion uses the least fixed point. The Boolean cast ensures that
even on arbitrary inputs the tag is `K`, `R`, the least program `BOT`,
or the greatest program `TOP`. Both equations below are required.

```text
t is a finite Scott list    iff    done t = I    and    rebuild t = t
```

If `done t = I`, some finite stage of the recursion gives a result other
than `BOT`. Induct on that stage. The extreme tags are impossible,
and rebuilding forces the input itself to be exactly the corresponding
constructor. At a cons, the tail again satisfies both checks. Compare
[an infinite tape that passes every valid equation](typed-substitution.md).
The distinction is in the representation. Here a finite list ends
with an observable empty case.

For an element type defined by `a x = b x`, add the equation
`map a t = map b t`. Pairing the three results on each side gives a
single equation. The elements can themselves be arbitrary programs.
See [ScottData.exact](../Hstar/Oracle/ScottListExact.lean) and
[ScottData.membership](../Hstar/Oracle/ScottListDomain.lean).

## An observer for the whole datatype

An observer `r` for a set `X` makes `r f ≤ r g` equivalent to
`f x ≤ g x` for every member `x`. Here `≤` denotes information order.
We can restrict the actions of a [trace observer](trace-observers.md)
by applying `r` to the continuation. With transition `d` the recursion is

```text
record r d f x = pair (f x) (r (fun a => record r d f (d a x)))
```

Order compares the outputs after every finite sequence of actions from
`X`. Start at `nil` with transition `cons` to observe the finite lists.
Conversely, an observer on lists sees every single element by a callback
that inspects only the head, with a constant answer on the empty list.
See [Restricted.observer](../Hstar/Oracle/ObservedOrbit.lean) and
[ScottData.reflect](../Hstar/Oracle/ScottListObserver.lean).

## Where the construction stops

An observer on the input type and an equation on the output type give
a function typing equation. For composition `B a f x = a (f x)` it is

```text
r (B a f) = r (B b f).
```

But take functions from lists to lists, with an available element on
each side. Evaluate a function at the list of length `n` consisting of
copies of a fixed element. These coordinates are jointly onto all
sequences of output lists. A completed table can choose an arbitrary
answer by input length. This is a semantic witness, with no claim of
finite definability for the table.

The [product obstruction](observation-cover.md) now applies. There is
no observer for the function type. One can check whether a program
belongs to that type and still need a universal guard to compare
functions taking such programs as arguments.
See [ScottData.arrow_eq and no_power](../Hstar/Oracle/ScottListArrow.lean)
and [lookup_at](../Hstar/Oracle/ListCasesByLength.lean).

These are intended model results. They leave open which equations have
short derivations from existing Horn rules. The definitions impose no
new theory symbols.
