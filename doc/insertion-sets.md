# Finite sets from one scan

One finite program on binary trees gives both membership induction
and the edge test needed for [bisimulation](matching.md). Quotienting
by bisimulation gives hereditarily finite sets. The resulting model
supports even power set, with all sets in the model finite.
Lean names below are relative to `Hstar.Observation.Completion.Insertion`.

## Programs

Interpret a leaf as empty and a fork as inserting the left child into
the set represented by the right child. Leaf labels are arbitrary.
Let `BOT` denote the least behavior and `⊔` program join.
[MemberScan](../Hstar/Oracle/MemberScan.lean) verifies the finite term
`scanTerm` with these equations for any program `p`.

```
scan p (empty i) = BOT
scan p (add x y) = p x ⊔ scan p y
```

The zero set of `scan p` consists of the trees all of whose immediate
members are zeros of `p`. `reads` proves this on arbitrary inputs to
the operator. `total` proves membership induction at the tree projection.
Taking `p` to be the equality test on *trees* yields the raw membership
edge test (`edges`). This test distinguishes representations. It is
bisimulation that identifies representations of the same set.

## Sets

[Matching.extensional](../Hstar/Oracle/BisimQuotient.lean) proves
extensionality of membership on the bisimulation quotient of any graph.
The [insertion instance](../Hstar/Oracle/InsertionSets.lean) has set
induction (`foundation`), order-independent insertion (`add_comm`) and
duplicate elimination (`add_idem`). For a nonempty alphabet, `extension`
says that a subset of the quotient is the member set of an object if
and only if it is finite. Thus `separation`, `replacement`, `union` and
`power` all hold. The proof of power set uses finiteness of the ordinary
power set and injectivity of the member-set map.

These are semantic proofs in Lean. They do not supply finite programs for
all these set operations, an infinite set or a proof-theoretic lower bound.

## Equality

[InsertionTerms](../Hstar/Oracle/InsertionTerms.lean) gives a finite test
*statement* for equality. Given finite spellings of the alphabet programs
and two trees, `distinguish_at` says the generated equation has no completed
solution exactly when the represented sets differ. `spell` supplies tree
terms from terms for the labels. `reflected_equality` yields one predicate
recognizing equality for all trees in the sense of nonzero output under
rank-one retention. No algorithm for finding roots is assumed.

```sh
lake build Hstar.Oracle.InsertionTerms
lake env leanchecker Hstar.Oracle.InsertionSets
lake test
```
