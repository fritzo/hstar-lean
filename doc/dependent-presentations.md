# Membership and observation for dependent types

Two independent capabilities explain which types can be used directly
as inputs to further type constructors. Dependent pairs preserve both.
Dependent functions get an exact membership equation, but using that
function space as the domain of another function can require a genuine
binder. All constructors here use finite programs and ordinary equality
or information order.

## The two capabilities

Write `f x` for application, `≤` for information order and `∘` for
composition. A presentation of a set `X` of completed behaviors gives
three finite programs `a, b, r` with these two properties.

```text
x in X              iff  a x = b x
r f ≤ r g           iff  f x ≤ g x for every x in X
```

We call the first pair a membership equation and the third program
an observer. Equality follows by comparing both ways. The requirements
concern **all** completed inputs. In particular, an equation must
reject malformed inputs. A certificate of membership is an ordinary
equation, with no need for a program computing its truth value.

For a family `Y x` use three more programs `c, d, t`. The triple
`c x, d x, t x` must work at each admitted `x`. A separate choice of
a term for each index would provide less than this uniformity. See
[ScottPresentation](../Hstar/Oracle/ScottPresentation.lean) and
[PresentedFamily](../Hstar/Oracle/PresentedFamily.lean).

## Two type constructors

A dependent pair consists of an `x` in `X` and a `y` in `Y x`.
Write `P x y k = k x y`, with projections `hd` and `tl`. Check that
the input `z` equals `P (hd z) (tl z)`, then check each field using
the indicated equations. Combine all three equations by pairing.
The observer nests the two observers.

```text
observePair f = r (fun x => t x (fun y => f (P x y)))
              = r (S t (curry f))
```

Here `S u v x = u x (v x)` and `curry f x y = f (P x y)`. The
construction preserves the same index on both sides of the comparison.
[ScottData.sigma](../Hstar/Oracle/PresentedPairs.lean) supplies the
three terms.

A dependent function `g` is required to take each `x` in `X` to an
element of `Y x`. Its behavior elsewhere is unconstrained. Membership
requires just

```text
r (S c g) = r (S d g).
```

[ScottData.pi](../Hstar/Oracle/PresentedFamily.lean) needs no observer
on the results. This is a useful stopping point even if the result
family itself consists of functions.

## A single program for every vector length

Use [finite Scott lists](observed-lists.md) of identity programs as
lengths. A vector is a list whose length, computed by replacing each
element with identity, matches the supplied index. An observer at
length zero evaluates at the empty list. The observer at the next
length uses the element observer over all possible first elements,
then the previous observer on the remaining positions.

[ScottData.uniform](../Hstar/Oracle/UniformPower.lean) works for any
transition and starting point, including an action with collisions.
The operator observing exactly `n` actions is computed by one fold on
the index. [ScottData.vec](../Hstar/Oracle/PresentedVectors.lean)
uses it to present all the fibers uniformly. Consequently we can both
check and observe pairs of a length with a vector of that length.
We can also check a function returning such a vector at every length.
[Binary stream certificates](stream-witness-rule.md) reuse the same
fold with different constructors.

## Where to retain a binder

Even the nondependent function space from lists to lists over inhabited
element types exposes independently readable natural numbers. Evaluate
at the lists of repeated copies of a fixed element and read output
lengths. Every sequence occurs, by a completed table indexed by input
length.

[Discovery.transfer](../Hstar/Oracle/StreamTransfer.lean) applies to
**any** domain with separate programs reading every coordinate and with
every sequence realized. If a result condition accepts identity and
rejects the least behavior, no [local verifier with an arbitrary
completed witness](search-boundary.md) recognizes precisely the programs
meeting that condition on this domain. The proof chooses a continuous
enumeration of the complement of a nonanalytic set of streams and
tests for a mismatch with the enumerated value. The reduction works
on every spelling of the input stream. It never has to choose a
continuous spelling of a witness.

For example, [ScottData.no_certificate](../Hstar/Oracle/ListStreamLimit.lean)
applies to equality with identity on the space of list maps.
One universal guard still suffices because the space has a membership
equation when the input list type has an observer and the output list
type has a membership equation. This leaves translation of supplied
proofs and search on finite fragments open.
