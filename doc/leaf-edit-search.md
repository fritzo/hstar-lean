# Single-leaf edits and program search

A program tree has application nodes and leaves drawn from a primitive
alphabet. A leaf edit changes the label of one existing leaf, leaving all
application nodes in place. The permitted changes can be specified by a
relation on leaf labels. A class is an equivalence class of programs, and
the class map sends each raw tree to its class. A bridge from one class to
another is a pair of representatives related by one permitted edit. Raw
terms with different application counts cannot be joined by leaf edits alone.

## When one edit suffices

Suppose one permitted edit takes a program that selects its first argument
to one that selects its second. Given any two programs, put them in the two
argument positions. The resulting raw terms belong to the desired classes
and differ at the same leaf. Conversely, when both selectors are expressible
and the class map respects application in function position, bridging every
pair of represented classes in one edit implies a bridge between the selector
classes themselves. `LeafEdit.hasSelectorEdit_iff` states this criterion.
[Lean criterion](../Hstar/Diffusion/LeafEdit.lean)

Write `S f g x = f x (g x)` for substitution and `K x y = x` for the
constant combinator. Application associates to the left. The selectors
`S (S K) K` and `K (S K) K` differ at the head leaf. Applying the first to
programs `x` and `y` gives `(S K x) (K x) y`, which reduces to `K x y = x`.
Applying the second to `x` and `y` gives `S K x y = y`. Each witness uses
exactly five more application nodes than `x` and `y` together. A cutoff that
contains the two target terms may need more space for the bridge witnesses.
[Lean construction and size bound](../Hstar/Diffusion/LeafEdit.lean)

Affine beta contraction substitutes an argument only when the bound variable
occurs at most once in the redex body. The lambda expansions of the two
selectors reduce to the first and second projections by such contractions.
Reducing under abstractions matters. In the expansion of `S K`, the two
uses of the last variable occur in `K x (f x)`, where `f` is the other
argument. Contracting the constant application first erases the second use.
The same strategy works for `S (S K) K`. A quotient containing these affine
reductions and compatible with application can therefore use the same
bridge. [Lean affine certificates](../Hstar/Diffusion/AffineSelectors.lean)

Expressiveness under application and the availability of leaf edits are
different conditions. The one-symbol basis `iota`, defined by
`iota f = f S K`, generates both `S` and `K` by repeated application. For
this basis of the pure lambda fragment each tree has only one possible
leaf label, so distinct-label replacement gives no edges. This obstruction
also applies to any mutation policy that permits no distinct leaf changes.
[Lean generation theorem](../Hstar/Diffusion/LeafEdit.lean)
