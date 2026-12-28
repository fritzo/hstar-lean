# Polymorphic bounds and arithmetic on programs

Every set of natural numbers occurs below the Scott closure combinator
`V`. Membership can be a single order comparison with a Church numeral.
The same `V` is the greatest element of the polymorphic iterator type
when types are interpreted as principal ideals. This connects the
[Church cast](church-order.md) to [second-order arithmetic](power-arithmetic.md)
in the observation completion.

There are two distinct proof results. A shallow semantics interprets
every arithmetic expression, with an external logical quantifier and
a semantic supremum for comprehension. Separately, seven Horn clauses
extend the [finite basis](open-basis.md) to export unary arithmetic
identities and range inclusions as equations of executable programs. The finite proof still
passes through encoded syntax. The shallow semantics by itself gives
no proof-theoretic lower bound for a finite set of order rules.

## Sets inside the iterator bound

A set is represented by the nondeterministic choice of its elements.
Write `c n` for the Church numeral that iterates a function `n` times.
Write `≤` for Scott order, `⊔` for binary join and `⋁` for an arbitrary join.
In [ChurchPower](../Hstar/Oracle/ChurchPower.lean) define

```text
name s    = ⋁ {c n | n ∈ s}
support x = {n | c n ≤ x}.
```

The essential point is independence, even for infinite joins. Decode
a Church program by applying it to the Scott successor and zero. Then
take the path that strips a successor exactly `n` times and succeeds
only at zero. Each step applies the observed value to fixed arguments,
so the entire path preserves arbitrary joins. It returns the greatest
value on `c n` and the least value on every different numeral. Thus
no join of other numerals dominates `c n`. This proves `Church.member`.

The resulting Galois connection is a retraction.

```text
name s ≤ x                 iff  s ⊆ support x
support (name s)            =   s
name (s ∪ t)                =   name s ⊔ name t
name s ≤ name t            iff  s ⊆ t
name s ≤ V
```

Here `V f x` is the least value above `x` preserved by `f`. Every finite
iterate lies below it. Arbitrary values can name sets, with distinct
values allowed to have the same support. Consequently a set quantifier
can range over all completed values, or just those below `V`, when the
body depends only on membership. Neither choice requires a predicate for
valid set codes. This does not imply that an arbitrary join of two
noncanonical values represents the union of their supports.

For any predicate `p`, even one containing set quantifiers, the following
eliminates the name from a membership test (`Church.envelope`).

```text
p m   iff   ∀ x, (∀ n, p n → c n ≤ x) → c m ≤ x.
```

The reverse implication uses the actual join of the generators. Generating
or eliminating this nested implication with a few shallow inference rules
remains open.

## A sharp bound for System F

Principal ideals turn several polymorphic types into familiar programs.
Interpret a type by an upper bound `a`, with membership `x ≤ a`.
Write `H a` for the largest test sending everything below `a` to the
least value and everything else to the greatest value. Let `K b`
be the constant function with value `b`, and `∘` be composition.
[PrincipalTypes](../Hstar/Oracle/PrincipalTypes.lean) proves

```text
a ⇒ b          = H a ⊔ K b
f ≤ (a ⇒ b)  iff  f a ≤ b  iff  H b ∘ f ≤ H a
H (a ⇒ b)      = H b ∘ (λf. f a).
```

Interpret universal quantification by intersection of ideals. The
following are exact greatest bounds, with every letter in a type
universally quantified and arrows associating to the right.

| Type | Greatest bound |
| --- | --- |
| a ⇒ a | Identity I |
| a ⇒ b ⇒ a | Constant formation K |
| a ⇒ a ⇒ a | Binary join J |
| (a ⇒ b ⇒ d) ⇒ (a ⇒ b) ⇒ a ⇒ d | Substitution S |
| (a ⇒ a) ⇒ a | Least fixed point Y |
| (a ⇒ a) ⇒ a ⇒ a | Closure V |
| (a ⇒ a) ⇒ (a ⇒ a) ⇒ a ⇒ a | Intersection of closures P |

The bottom value satisfies every bound. For totality we use the
independent comparison interpretation from [OrderSystemF](../Hstar/Oracle/OrderSystemF.lean).
[PrincipalSystemF](../Hstar/Oracle/PrincipalSystemF.lean) proves both
`f V ≤ V` and preservation of genuine finite numerals for every erased
closed System F term from Church numerals to Church numerals.
The example `diagonal_joint` instantiates the same input at two different
types. Erasure leaves `W I`, where `W f x = f x x`.

## Folds and their failure tests

One preservation condition suffices for a whole family of quantified types.
Suppose `f ≤ domain x` is equivalent to `step f x ≤ x`.
[PrincipalFolds](../Hstar/Oracle/PrincipalFolds.lean) identifies both bounds.

```text
∀ x. domain x ⇒ x       = Y ∘ step
∀ x. domain x ⇒ x ⇒ x   = V ∘ step
```

For binary branching, `domain x = x ⇒ x ⇒ x`, the iterator bound is
`V ∘ W`. For lists with element bound `a` it is `V ∘ (λf. f a)`.
These are upper bounds, with no implied termination claim.

[SignedFolds](../Hstar/Oracle/SignedFolds.lean) also constructs their exact
failure tests. Supply a generator `k` with `k (H x) x = domain x`.
The bound-pair combinator `D` built from the pair constructor `A`
takes a callback and joins its values on all pairs `(H x, x)`.
The two callbacks take the test `h`, the bound `x` and a candidate `p`.

```text
H (Y ∘ step) = D (λh x p. h (p (k h x)))
H (V ∘ step) = D (λh x p. h (p (k h x) x))
```

Theorems `Acts.more` and `Acts.param` add a recursive input or a fixed
parameter. The latter takes both the parameter and its test. No uniform
program for `H` on arbitrary inputs is assumed.

## From arithmetic to equations

The two interfaces share their number representation.
[ChurchArithmetic](../Hstar/Oracle/ChurchArithmetic.lean) proves
`Hstar.Power.Native.faithful` by induction on all expressions of the
two-sorted calculus. Numbers pass the three Church checks. Set inputs
are unrestricted. Membership is order, and arithmetic runs through
the Scott decoder and encoder. A set name is interpreted by the
supremum above. Logical implication and quantification remain in Lean.

[ChurchExport](../Hstar/Oracle/ChurchExport.lean) gives a finite path
to actual equations. A second unary predicate certifies a pair consisting
of an open expression code and its executable program. Two ground facts
cover the input and zero. Three rules build successor, sum and product.
The sixth rule takes two certified pairs and acceptance by the existing
basis of their universally quantified equality. It concludes equality
of the two programs guarded on finite Church inputs. Each rule uses at
most two variables. Theorem `Export.checked` proves soundness in the
completion and `Export.Rules.reflect` derives the conclusion for any
source proof of the equation. The example `Export.add_zero` recovers
guarded identity for addition of zero.

## Exporting an unbounded search

The seventh clause turns range inclusion into a guarded equation for a
recursive search. [ChurchSearch](../Hstar/Oracle/ChurchSearch.lean)
uses only one extra clause and reuses both unary relations. Write
`B f g = f ∘ g` for composition and `C f x y = f y x` for exchange.
For arbitrary completed programs `s` and `f`, the search program is

```text
search s f = V (C B s) f.
```

This is the least function above `f` closed under precomposition by
`s`. On a sequence with `s x(n) = x(n+1)`, its value at `x(0)` is the
join of the values `f x(n)` over all natural numbers. Theorem
`Orbit.search_at` needs no additivity of the step or the observation.
The join stays in function position.

For each input `n`, compare the first program's output at `n` with
the second program's output at successive numbers starting at zero.
Equality returns identity and inequality returns bottom. The join
therefore returns identity exactly when a match exists. The search
returns a verdict, with no selected witness. Theorem `Export.range_iff`
identifies the guarded constant-identity equation with

```text
∀ n, ∃ m, a(n) = b(m).
```

Theorems `Export.search_checked` and `Export.search_reflect` verify the
clause and its use with a proof from full second-order arithmetic.
`Export.search_identity` starts from a finite proof that each input
occurs in the identity's range. The recursive computation still has to
search from zero. `Export.search_missing` refutes the analogous equation
when the second program is constantly zero.

The two certified programs are still univariate polynomial expressions.
The identity example uses elementary logic. A stronger benchmark would
export termination of a recursively defined program whose proof requires
substantial induction. Neither proof size nor enumeration rank is bounded
by the seven-clause count.

## Verification

Run `lake build Hstar.Oracle.ChurchSearch Hstar.Oracle.PrincipalSystemF Hstar.Oracle.SignedFolds`
and `lake test`. The pinned statements are in
[Test/Headlines/Oracle.lean](../Test/Headlines/Oracle.lean).
