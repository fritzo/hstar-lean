# One switch equation for comprehension

A single equation certifies that *every* subset of a carrier can be
named by a program in the completion. With a linear observation
pattern the name is simply the join of the elements of the subset,
and membership is the ordinary program order.

## The law

Think of a program `m x y` as choosing between two values. For
every pair `x,y` in the carrier and every observation `f`, require

```text
m x y (f x) (m x x (f y) BOT) = f y
```

Here `BOT` and `TOP` are the least and greatest programs. Application
associates to the left. A switch choosing the first value on equal
inputs and the second on different inputs satisfies the law.
[Diagonal.Switch](../Hstar/Oracle/SwitchTest.lean) needs no assumption
that an arbitrary candidate is a two-valued switch.

* For a point `x`, the test `m x x TOP BOT` cannot be `BOT`.
  Otherwise take the constant greatest observation in the equation
  at `x,x`. The outer switch would return `BOT` and `TOP` at once.
* Whenever `x` is not below `y`, some observation gives `TOP` on
  `x` and `BOT` on `y`. The equation and monotonicity give
  `m x y TOP BOT = BOT`.
* Distinct points must be incomparable. If `x ≤ y` strictly, the
  second fact gives `m y x TOP BOT = BOT` and monotonicity contradicts
  the first. Thus the test isolates each point in either argument.

This already suffices for [boxed membership](diagonal-equations.md).
In fact `m x y a (m x y a BOT)` gives `a` on the diagonal and
`BOT` elsewhere. The inner call here uses `x,y` as its two inputs,
where the law itself uses `x,x` in the inner call.

## Removing the box

Use the first argument in function position once. Let `w` be any
program, and `h,t` the projections of a pair. Define

```text
m x y = x (h (w y)) (t (w y))
```

For any subset let `p` be the join of its elements.
[Switch.exact](../Hstar/Oracle/SwitchDirect.lean) proves that `x ≤ p`
on the carrier holds exactly for members. For an omitted point `y`,
apply the join to the two arguments determined by `w y`, then to
`TOP` and `BOT`. Application preserves arbitrary joins in the function
position, so the result is the least program, whereas the point itself
passes the test. This argument also covers an empty subset.

## Before using comprehension

[Flat.Native.cert](../Hstar/Oracle/SwitchPrinciple.lean) derives
the equation on Scott data from program conversions, logical rules
and fixed point induction alone. The recursive switch selects with
`K a b = a` and `K I a b = b`, where `I` is identity.
[Choice.linear](../Hstar/Oracle/SwitchCases.lean) gives the finite
program `w` witnessing the required use of the first input.

[Choice.inspect_eq](../Hstar/Oracle/SwitchProof.lean) first uses
[simultaneous induction](diagonal-equations.md) to prove
`m x y (f x) (f y) = f y` for every observation at once.
The two-successor step precomposes the observation with successor.
A separate induction gives `m x x = K`. Equality replacement then
inserts the inner call. The proof uses no equations for join.

```sh
lake build Hstar.Oracle.SwitchModel
lake env leanchecker Hstar.Oracle.SwitchProof Hstar.Oracle.SwitchModel
```
