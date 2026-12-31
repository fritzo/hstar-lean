# When a type is a three-valued test

A dependent function judgment can be a single equation even when no
three-valued program recognizes the function type. The distinction is
between checking a proposed section and computing a test for use at the
next type.

## The algebra

All variables range over `Completion`, the completed order of observable
program behaviors. Write `BOT` and `TOP` for its least and greatest
elements, `I` for identity, and `S` for substitution, so
`S p f x = p x (f x)`. The program `SEMI` is a closure whose fixed points
are exactly those three values. Composition is written `∘`.

A test satisfies `SEMI ∘ p = p`. Interpret `p x = I` as admission, with
`BOT` for lack of evidence and `TOP` for error. On an admitted row,
`S p f` reads `f` verbatim. On other rows it ignores `f`. This preserves
the distinction between error and lack of evidence.

| Judgment on every admitted x | Equivalent program fact |
| --- | --- |
| `f x ≤ g x` in observation order | `S p f ≤ S p g` |
| `f x = g x` | `S p f = S p g` |
| `q x = I` | `S p q = p` |
| `q (f x) = I` | `S p (q ∘ f) = p` |
| `q x (f x) = I` | `S p (S q f) = p` |

Only the **left** test assumption is required. In particular the family
`q` need not respect any range restriction outside the intended inputs.
On tests the operation `p * q = S p q` is associative and idempotent
and satisfies `(p * q) * p = p * q`. This is a left regular band.
Its accepted inputs form the intersection. The order of evaluation
matters to its answers at rejected inputs.

## Limits

Two different obstructions matter to the embedding.

* For any program, even without the test equation, exact success is order
  convex by monotonicity. It cannot pick just the two extremes.
* For a test, success at a nonempty directed supremum requires success at
  some stage. Take an infinite family of separated values and normalize
  the join of all their equality probes by `SEMI`, obtaining a test `d`.
  The finite initial segments increase to `d`. The limit maps every
  admitted input to a success of `SEMI`. Each initial segment fails at
  the first omitted value. Thus even the ordinary function type from
  `d` to `SEMI` has no such test. This uses no assumption that `d`
  rejects everything outside the separated family. The domain has finite
  syntax and the impossibility covers arbitrary completed recognizers.

Allowing a different arbitrary default at each rejected row does not
help pointwise erasure. Suppose `r x` is identity at members and a
constant elsewhere. Write `DIV` for the program returning `BOT` at
`BOT` and `TOP` elsewhere, and `⊔` for join. Then

```
p x = r x I ⊔ DIV (r x BOT)
```

is a test for precisely the members. On a constant row with value `v`,
the result is `BOT` for `v = BOT` and `TOP` otherwise. The theorem
says nothing against changing the index set or testing a whole equation.

## Review

The theorems are in `Hstar.Observation.Completion.Dependent`.
Start with `keep_le_iff`, `section_iff`, `Code.sections_iff`,
`Code.finite_obstruction`, `erases_iff` and `no_eraser`.

```sh
lake build Hstar.Oracle.PointwiseMask
lake env leanchecker Hstar.Oracle.TestBand Hstar.Oracle.TestLimit Hstar.Oracle.TestTerms Hstar.Oracle.PointwiseMask
```
