# Following all finite paths with a single program

One comparison tests two state machines after every shared finite
sequence of actions. Both machines and every action may be arbitrary
completed programs. The observer itself needs only finite programs.

## A record of experiments

A machine has a curried transition `d`, an initial state `x` and an
output function `f`. Action `a` takes `x` to `d a x`. Write `run d x l`
for the state after reading list `l` from left to right. With `pair`
the usual two-field constructor, use the least fixed point in the
following equation.

```text
record d f x = pair (f x) (fun a => record d f (d a x))
test d x f   = record d f x
```

[TraceTest.value_key](../Hstar/Oracle/TraceTest.lean) gives the
finite expression for `test` with any two program terms supplied.
For a second machine `e,y,g`, [test_le](../Hstar/Oracle/TraceComparison.lean)
gives the exact information order law.

```text
test d x f ≤ test e y g
    iff    for every l, f (run d x l) ≤ g (run e y l)
```

One direction follows the requested projections. For the converse,
relate states when every remaining experiment gives ordered outputs.
The relation is closed under taking the same action on both sides.
Every finite recursive approximation on the left lies below the full
right side at related states. Continuity takes the limit. This proves
the stronger simulation rule for **any** relation with output order
and closure under shared actions. The relation is a proof device.
The conclusion uses just ordinary program order.

## Induction without testing membership

The orbit is the set of states reachable from `x` by finite lists of
actions. Taking the two machines equal except for their output programs
gives an observer for that domain. With `I` the identity program and
`∘` composition, [OrbitObservers](../Hstar/Oracle/OrbitObservers.lean)
proves these consequences.

* If `r (d a z) = e a (r z)` for all `a,z`, then
  `test d x (f ∘ r) = test e (r x) f` for every `f`.
* In particular, a program commuting with every action and fixing
  `x` acts as identity on the orbit. The conclusion is simply
  `test d x r = test d x I`.

Having an exact observation law is weaker than having a decoder or
a membership decision. It also need not persist through [intersection
of domains](search-boundary.md).

## Review

Use the namespace `Hstar.Observation.Completion.TraceTest`.

```sh
lake build Hstar.Oracle.OrbitObservers
lake env leanchecker Hstar.Oracle.TraceTest Hstar.Oracle.TraceComparison Hstar.Oracle.OrbitObservers
```
