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
constant combinator. Let `I x = x` be the identity and `F = K I` the second
selector. If `K` and `F` are editable primitive labels, their two applications
to `x` and `y` give the bridge directly. Application associates to the left.
With only the ordinary `S` and `K` labels available, the selectors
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
extends to an alphabet made of several aliases for `iota`, since changing
between aliases preserves the meaning of every application context.
[Lean generation theorem](../Hstar/Diffusion/LeafEdit.lean)

## Replacing an entire subtree by a leaf

If the edit may discard the children of an internal node, a different
sufficient condition applies. In the pure lambda calculus, suppose a
primitive `A` reduces to a head normal form `λ x₁ … xₙ. xᵢ t₁ … tₘ`.
The `x` names are bound variables and the `t` terms are the arguments to
the head variable `xᵢ`. Choose `n` closed test arguments, giving the
`i`th argument the value that ignores `m` inputs and returns the second
projection. Then `A` applied to this test returns the second projection.
A closed term that ignores all `n` tests and returns the first projection
can occupy the edited position before `A` replaces it. Appending the two
programs to the test gives a directed bridge for any ordered pair. A
combinator basis that represents all closed lambda terms supplies these
test programs and both projections. Applying the identity to the first
selector term makes the edited position internal if required. In a pure
lambda basis of this kind some primitive has a head normal form, because a
closed application tree whose head primitive has no head normal form cannot
represent the identity.
This argument uses ordinary beta conversion. The reversible-walk results
below apply to subtree deletion when reverse insertions are also available.

## How much probability a bridge carries

For a finite reversible walk, write `p` for raw stationary mass, `K` for
raw transition probabilities, `q` for the class map, and `π` for stationary
class mass. Here the kernel `K` is separate from the constant combinator
used above. If raw `u` and `v` witness an edit from class `a` to class `b`,
their contribution to the projected kernel is `p(u) K(u,v) / π(a)`.
Distinct witnessed edges can be summed. The bounded-selector theorem
ensures a positive transition when the finite space contains the witnesses,
the finite labels agree with the ambient classes on that space, and the raw
edit has positive rate. For a partial partition it suffices to certify the
two refactorings in that partition for the pair at hand.
[Flow bound](../Hstar/ForMathlib/MarkovSearch.lean) · [Bounded syntax instantiation](../Hstar/Diffusion/LeafWalk.lean)

For a concrete calculation, take `x = K` and `y = S K`, and include just
these two terms and their selector-wrapped bridge terms `u` and `v`. The
two target terms have different application counts, while `u` and `v`
differ at one leaf. Assign total mass `ε` to the two bridge terms and
total mass `1 − ε` to the two unwrapped terms, splitting each mass equally.
Take `0 < ε < 1`. Give the bridge edit probability `r` in either direction,
where `0 < r ≤ 1`, and hold otherwise. The raw walk from `x` stays at `x`.
The quotient crosses in each direction with probability `ε r` per step,
so the mean time to the other class is `1/(ε r)`. The two-state spectral
gap is `2 ε r`, from the ratio of energy to variance under equal class
masses. The mean time can grow without bound and the gap can approach
zero even with a one-edit bridge.

## Bounds from a mass estimate

The spectral gap is the infimum of Dirichlet energy divided by stationary
variance over functions of positive variance. Suppose the stationary flow
of a finite reversible chain is at least `δ π(a) π(b)` between every two
distinct states `a` and `b`, where `0 < δ ≤ 1`. Independent redraw from `π`
has energy equal to variance, giving a spectral gap of at least `δ`.
For a nonempty target with stationary mass `m`, each step from outside has
entry probability at least `δ m`. Survival through `n` steps is at most
`(1 − δ m)^n` and the expected number of steps to entry is at most
`1/(δ m)` from any start. The tail sum solves the first-step equations,
and the solution is unique whenever each outside state has a positive
one-step transition into the target. These results supply the quotient
solution for the stationary mean comparison when the raw chain also has
a solution. [Lean spectral and first-hit bounds](../Hstar/ForMathlib/MarkovSearch.lean) · [Stationary mean comparison](markov-quotients.md)

For the finite walk weighted by a probabilistic context-free grammar,
give each primitive label and application node a positive weight. Let
`w(t)` be their product over a tree `t`, and normalize with the sum `Z`
of weights over the chosen finite syntax space. The two selector wrappers
multiply `w(x) w(y)` by fixed positive factors `A₁` and `A₂`, respectively.
In the three-label alphabet, a tree with `L` leaves has exactly `2L`
distinct one-leaf neighbors before the cutoff. The proposal gives each
neighbor probability `1/(2L)` and holds when the proposed tree is outside
the finite space. With Metropolis acceptance for the normalized law `p = w/Z`,
`selector_flow_eq` gives the stationary flow of the bridge

\[
  \frac{\min(A_1,A_2) Z}{2L}\,p(x)p(y).
\]

The checked factors are `A₁ = w_app^5 w_S² w_K²` and
`A₂ = w_app^5 w_S w_K³`, where the subscripts denote the application,
substitution, and constant production weights. If the wrappers fit an
application budget `N`, then `L ≤ N + 1`, giving a uniform coefficient
by replacing `L` with `N + 1`. The formal construction normalizes on the
given finite space. [Lean proposal and flow formula](../Hstar/Diffusion/PCFGWalk.lean)

For fixed classes, choose a set of raw representatives from each class
such that the wrapper for every pair in their Cartesian product fits the
cutoff. The final two arguments recover the source pair, so distinct pairs
produce distinct witnessed edges. If the displayed prefactor is always at
least `c` on these pairs and each chosen set has at least a fraction `ρ`
of its class mass, summing the flows gives the coefficient `c ρ²` in front
of `π(a) π(b)`. The Lean bounds give a spectral gap of at least `c ρ²`
and an expected hitting time of at most `1/(c ρ² m)` for a target of
stationary mass `m`, using a positive coefficient at most one. Availability
can be certified by the two local refactorings or by a covered size budget
and an exact classification on the bounded space. [Lean coverage and search bounds](../Hstar/Diffusion/PCFGWalk.lean)

These estimates also compose with semantic conditioning. If the passing
set has original stationary mass `s`, the same lower-flow comparison gives
coefficient `c ρ² s` for the conditional law. A bounded search experiment
can measure eligible representative mass, edit rate, and the cost of
extracting and evaluating representatives on that support.
[Class reweighting and conditioning](markov-quotients.md#class-weights-and-conditioning)

## Review

```sh
lake test
lake env leanchecker --fresh Hstar.Diffusion.LeafEdit
lake env leanchecker --fresh Hstar.Diffusion.AffineSelectors
lake env leanchecker --fresh Hstar.Diffusion.LeafWalk
lake env leanchecker --fresh Hstar.ForMathlib.MarkovSearch
lake env leanchecker --fresh Hstar.Diffusion.PCFGWalk
```
