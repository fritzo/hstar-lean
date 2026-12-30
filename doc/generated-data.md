# Second-order reasoning from generated data

One enumerator can supply both membership and restricted program order.
Two case equations let us specialize the same rules to different datatypes.
The most unexpected example uses the type constructor itself to read back
the domain of a function space. Arithmetic becomes a test of the strength
of the rules.

The setting is the completed observation model `Hstar.Observation.Completion`.
Lean names below are relative to this namespace unless qualified by `Hstar`.
Application associates to the left, `∘` denotes composition, `≤` is observation
order, `⊔` is join, and `BOT` and `TOP` are its least and greatest elements.
The [original arithmetic interpretation](shallow-arithmetic.md) remains available.
[Stream reflection](stream-reflection.md) compiles the same formulas to
one finite program and an external level of counterexample exclusion.

See [predicate projections for branching data](data-projections.md) for the
finite construction on products, sums and binary trees.

## A case study in type construction

The existing pair binder `A` is a left inverse of the partially applied
function-space constructor `ARROW`. For every completed program `a`,

```text
ARROW a r t x = r (t (a x))
A (ARROW a) = a
```

Here `A` joins over pairs of programs `r,t` with `r ∘ t ≤ I`, where `I`
is identity. Every such pair gives a result below `a x` at input `x`.
The identity pair attains equality. No closure hypothesis on `a` is needed.

Let `K a b = a` choose the first handler and `INR x a b = b x` pass a
payload `x` to the second. A seed `z`, a step `s` and a decoder `k`
satisfy `Shallow.Splits z s k` when

```text
k z = K
k ∘ s = INR
```

| Presentation | Seed | Step | Decoder |
|---|---|---|---|
| Scott | `K` | `INR` | `I` |
| Function spaces | `ARROW K` | `ARROW ∘ INR` | `A` |
| Tree branch | `leaf a` | `fork l` | Inspect the outer tag, discard the payload or left child |

In the last row the payload `a` and left child `l` are arbitrary and fixed.
For the middle row the first two values are `ARROW K` and
`ARROW (INR (ARROW K))`. These are partially applied constructors.
There is no assertion that the values are closure operators.
More generally a retraction `r ∘ t = I` transports any row to
`(t z, t ∘ s, k ∘ r)`. The returned child already has the desired representation.
See [ArrowData](../Hstar/Oracle/ArrowData.lean), especially
`Shallow.Splits.arrow_domain` and `Shallow.Splits.transport`.

## What strength is checked?

The same finite rule schemata admit a translation of every closed proof
in the repository's full second-order arithmetic calculus.

* [ScottCases](../Hstar/Oracle/ScottCases.lean) defines `Shallow.Splits.Uniform`
  on a single unary predicate of accepted programs. It requires logical,
  formation, fold and data rules conditional on the two equations. For any
  such predicate, any matching triple and any proof `Hstar.Power.Deriv .full q`
  of a closed sentence `q`, `Shallow.Splits.translation` proves acceptance
  of its translation. The equations choose a presentation within these rules.
* `Shallow.Splits.uniform_valid` verifies all instances simultaneously for
  semantic validity. [GeneratedSemantics](../Hstar/Oracle/GeneratedSemantics.lean)
  proves `Shallow.Splits.faithful`. For **every** closed sentence its translation
  is valid exactly when the sentence is true in the standard model, quantifying
  over all subsets. `Shallow.Splits.represent` supplies the set witnesses.
  The arrow specializations are `Shallow.Splits.arrow_translation` and
  `Shallow.Splits.arrow_faithful`.
* These results give a proof-theoretic lower bound and a separate semantic
  equivalence. Completeness of proof search, an upper bound on consistency
  strength and an ordinal analysis remain open.

The [fold rules](../Hstar/Oracle/FoldBasis.lean) use an initial function
`f`, an action `h`, and a shared parameter `x`. The decoder gives a finite
fixed-point program `R` satisfying the equations below for every child `y`.
The last two lines are definitions in the interpretation.

```text
R f h x z     = f x
R f h x (s y) = h (R f h x y) x
add           = R I (K ∘ s)
mul           = R (K z) add
```

The same decoder constructs one exact selector for each finite path,
a left inverse and a tag test. The [enumeration interface](../Hstar/Oracle/EnumerationBasis.lean)
also exports proved identities as equalities between guarded programs
(`Shallow.Enumerated.export_eq`). The uniform schemata can use five variables
per clause, three for a presentation and two for programs. Specializing
at a known triple leaves at most two program variables.

There is a cost to this generality. Counting one field per rule gives 15
shared logic fields, 16 additional fold and carrier fields and seven data
certificates, 38 in total compared with 29 in the original presentation.
This measures the Lean interface before simplification or compilation.
Specialized instances can share the 15 logic fields. Whether the extra
rules shorten derivations is an empirical question.

## How can enumeration replace a type test?

The enumerator keeps the callback inside the join, preserving repeated uses
of a single input. Let `D` be a carrier, `E` its enumerator, and `p,f,g`
programs. Write `CI x f = f x` for boxing, `C f x y = f y x` for exchange
and `S p f y = p y (f y)` for substitution. Write `join` for a supremum
in the completion. Define the guard `G` by the second line.

```text
E f   = join over y in D of f y
G f p = E (S p f)
G f ≤ G g          iff  for every y in D, f y ≤ g y
x belongs to D     iff  there exists p with C G p = CI x
```

The two equivalences require selectability. Each member has some selector
returning `I` there and `BOT` on all other members. Apply the guarded
comparison to that selector to read off a single inequality. The converse
uses monotonicity. The last line defines membership by one shallow existential
equality, even at arbitrary partial inputs. [SelectorGuard](../Hstar/Oracle/SelectorGuard.lean)
proves `Generation.guard_exact`, `Generation.select_box_iff` and the converse
criterion `Generation.selectable_iff`. There is no uniform selector algorithm
in the hypothesis.

For the orbit of a seed under a step, take `E = CI z ∘ V (C B s)`,
where `B` is composition and `V` is universal closure. The shift `C B s`
maps a callback `p` to `p ∘ s`. The following two tests separate
comprehension from induction.

* [DiscreteComprehension](../Hstar/Oracle/DiscreteComprehension.lean)
  proves `hasKernels_iff`. Every relative subset is a zero set
  `{x in D | p x = BOT}` precisely when each member has a finite program
  nonzero there and zero on the entire remainder. Pairwise tests alone
  do not supply that witness. Given a carrier formula correct on all inputs,
  `Shallow.Basis.comprehension_iff` and `Shallow.Basis.unequal_iff_isolated`
  reduce semantic comprehension to comprehension for disequality with a
  parameter. The subset witnesses may require infinite joins.
* [GuardedGeneration](../Hstar/Oracle/GuardedGeneration.lean) proves
  `Generation.covers_iff_induction`. Given this isolation, an exact guard
  for `D`, a seed in `D` and closure under the step, full induction is
  equivalent to `G CI ≤ G (K E)`. Without isolation the inequality still
  gives induction for zero sets. `Generation.coverage_without_induction`
  shows why that distinction matters.

## Beyond a unary constructor

There are three other ways to organize data in this model. Each puts a
different operation from the existing algebra to work.

**Intersection for words.** For two steps `s,t`, let `P u v = V (u ⊔ v)`
be type intersection. The expression `CI z ∘ P (C B s) (C B t)` enumerates
all finite words applied to the seed. Its intermediate type consists of
callbacks decreasing under both steps. No unique parsing is required.
[IntersectionWords](../Hstar/Oracle/IntersectionWords.lean) proves
`Generation.words_enumerate` and `Generation.join_before_shift_fails`.
Joining the steps before precomposition introduces a spurious result even
for constant steps. A callback applying its argument to itself can observe
an interaction between the two alternatives.

**Structural induction for trees.** Given a seed enumerator `E` and any
binary program `b`, form the least fixed point `T` of

```text
T f = E f ⊔ T (fun x => T (fun y => f (b x y)))
```

[BinaryGeneration](../Hstar/Oracle/BinaryGeneration.lean) proves
`Generation.closeBinary_eq`, an equality with the join of boxes of exactly
the generated values. Each child is chosen independently and held fixed
throughout the callback. `Generation.binary_induction` gives the corresponding
coverage criterion for closed isolated carriers with an exact guard.
[SelectableTrees](../Hstar/Oracle/SelectableTrees.lean) supplies the
construction for tagged binary trees. Over a selectable alphabet with an
enumerator, `Generation.Trees.guards` and `Generation.Trees.comprehension`
apply to the entire tree type. The arithmetic interpretation above uses
only one branch. A calculus using a binary fold as its sole recursor would
go further.

**Order and observations for partial data.** A closure's complete set of
fixed points supports all relative zero sets only for the constant `TOP`
closure (`kernels_fixed_iff`). An alternative is to keep partial data and
single out completed observations. Intersect the zero sets of all tests
`p` satisfying `p z = BOT` and `p ∘ s ≤ p`. By
[InvariantData](../Hstar/Oracle/InvariantData.lean),
`Generation.invariant_iff_box` identifies this hull with `CI x ≤ E`.
It contains `BOT`. For a selectable orbit, the genuine data are precisely
the greatest elements of some observable neighborhood in the hull. In
other words, there is a test nonzero at the point, and every other hull
point where it is nonzero lies below that point. This is
`Generation.observed_maximum_invariant_iff`. Mere membership in all these
invariants would admit too much.

## Connections and open experiments

The guiding distinction is between how a value computes and what observations
justify induction over all values.

* [Leivant on intrinsic typing](https://arxiv.org/abs/1312.6323) treats
  data predicates over untyped programs. Here the same program can be
  compared on several carriers by changing its enumeration.
* [Awodey, Frey and Speight on impredicative encodings](https://www.contrib.andrew.cmu.edu/~awodey/preprints/impred.pdf)
  distinguish recursion from the stronger uniqueness and induction
  properties of inductive types. Here coverage carries the extra burden.
* [Girard, Lafont and Taylor, chapter 15](https://people.mpi-sws.org/~dreyer/ats/papers/girard.pdf#page=132)
  relate System F, the polymorphic lambda calculus, to intuitionistic
  second-order arithmetic via representation of functions. The proof
  translation here uses this repository's own full calculus.

The [frozen comparison experiment](orbit-probe.md) suggests specializing
at recognized triples and inserting the enumerator explicitly. Writing
guarded applications directly as compositions exposed 536 versus 314
proved comparisons in one graph and 387 versus 18 in the other. Neither
graph contained a tested spelling of the enumerator for any matched triple.
Thus the comparison counts concern other orbits. They measure availability,
leaving the speed and length of newly discovered proofs open.

A controlled trial could compare the original arithmetic rules, fixed
instances and uniform rules with equal initial term budgets and identical
held-out goals. Track how many goals have both operands present, how many
are decided, proof steps for common successes, time to first proof and
new classes per success. Include a tree goal where the two children differ
and a word goal sensitive to premature joins. This would distinguish
cheap specialization from genuine reuse across datatypes.

Two further conjectures would change what the engine has to store. Can a
single binary fold interpret every unary presentation by fixing a branch,
with guard export commuting with that embedding? Can the two-generator
intersection be generalized to an enumerated family of constructors by
joining their callback shifts? The latter would give a candidate for
infinitely branching signatures without pushing a join through an unknown
argument. Neither extension is checked here.

## Review

The following checks replay the main example and run the project suite.

```sh
lake build Hstar.Oracle.ArrowData
lake env leanchecker Hstar.Oracle.ArrowData
lake test
```

[The pinned statements](../Test/Headlines/Oracle.lean) include the hypotheses
and reported axiom dependencies.
