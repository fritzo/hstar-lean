# Bisimulation by one guarded comparison

Two transition tests and two enumerators suffice to compile a test
for bisimulation on arbitrary presented types. The result uses one
program comparison. It contains no carrier projections and no calls
to the equality tests of the presentations. A proposed invariant can
be tested directly. Searching for one still quantifies over completed
predicates. Lean names below are relative to
`Hstar.Observation.Completion`.

## The duality

The same inequality certifies inductive closure on zeros and
coinductive closure on nonzeros. Let `X` be the goal type and `Y` the rule
type, with [predicate projections](data-projections.md) `P` and `Q`.
Write `D f = Q ∘ f ∘ P` for normalization, `∘` for composition and `≤`
for observational order. A box for a graph sends a set to the indices
whose successors all belong to that set. Let `a` and `b` be boxes for
the premise and conclusion graphs, respectively. Given a predicate
`p`, its support consists of goals where its value differs from the
least behavior `BOT`. Then

```
D b p ≤ D a p
```

holds exactly when every rule concluding a supported goal has some
supported premise. [PredicateSpace.dual_closed](../Hstar/Oracle/TypedRules.lean)
works even with multiple conclusions or no premises. The complement of
the least generated set is the largest such support.

## The matching game

A goal is a pair of states from two transition systems. A rule chooses a
side and an edge on that side. It concludes the current pair and requires
all pairs obtainable by matching the edge on the other side. Invalid edge
choices have no conclusion. Thus a supported pair must admit a reply to
each challenge. `Matching.comparison` and `Matching.distinguishable`
identify the two readings as bisimulation and inductive distinguishability.
Cycles are allowed.

[MatchingPrograms](../Hstar/Oracle/MatchingPrograms.lean) builds the rule
graphs with products and a disjoint sum. Each edge test takes a source,
a candidate successor and a callback result. Its output must vanish
exactly when the edge implies that the callback result vanishes.
The construction does require edge tests. It does not convert an arbitrary
box to such a test.

## Removing the projections

The compiled graphs read just the zero set on raw inputs. Let `E`
enumerate challenges, `G = guard E` restrict comparison to them, and
`DIV` map nonzero results to the greatest behavior while preserving zero.
[Matching.erase](../Hstar/Oracle/GuardedMatching.lean) gives the equivalent test

```
G (b p) ≤ G (DIV ∘ (a p))
```

Here `p` is arbitrary. Only one side needs normalization. The proof
uses the availability of point selectors, while the output needs only
the enumerator. For states `x` and `y`, bisimilarity means that some
passing `p` is nonzero at their pair. `Matching.Syntax.comparison_at`
and `Matching.Syntax.exclude_at` verify [finite syntax](../Hstar/Oracle/MatchingTerms.lean)
for the comparison and for one equation with no completed solution
exactly when the states are distinguishable. No finite separating
strategy follows merely from this semantic statement.

## Cost of the two spellings

Sharing helps both versions, and the guard removes further syntax.
Each entry gives expanded application nodes followed by distinct
application subterms shared across both sides. The last column measures
the whole guarded exclusion program. The same state type occurs on both
sides, and all edges are enabled to isolate the cost of the compiler.
This is a syntax comparison only. The all-edges example admits much
simpler proofs than either generic translation.

| States | Projected | Guarded | Exclusion |
| --- | ---: | ---: | ---: |
| Singleton | 38078 / 210 | 13951 / 161 | 22632 / 204 |
| Trees on one label | 148048 / 244 | 46781 / 183 | 74724 / 227 |
| Trees on two labels | 184230 / 255 | 59031 / 188 | 94476 / 233 |

Run `lake build Hstar.Oracle.MatchingTerms Hstar.Diffusion.LeafEdit`
then save this snippet and pass its filename to `lake env lean`.

```lean
import Hstar.Oracle.MatchingTerms
import Hstar.Diffusion.LeafEdit
open Hstar Hstar.Observation.Completion Matching.Syntax
def apps : Term → List Term
  | .app f x => .app f x :: (apps f ++ apps x)
  | _ => []
def report (l r : Term) :=
  (l.appCount+r.appCount, (apps l ++ apps r).eraseDups.length)
def countSyntax (a : DataTerms) (t x : Term) :=
  let goal := (a.prod a).project
  let half := (a.prod a).prod a
  let rule := (half.sum half).project
  let norm := fun f => Term.comp rule (Term.comp f goal)
  let b := both (start t) (start t)
  let ans := reply a.enum t
  let q := exclude a.enum a.enum t t x x
  (report (norm b) (norm (both ans ans)),
    report (lhs a.enum a.enum t t) (rhs a.enum a.enum t t),
    q.appCount, (apps q).eraseDups.length)
def u := DataTerms.one .identity
#eval countSyntax u u.test .identity
#eval countSyntax u.trees u.test (.app .inl .identity)
#eval countSyntax (u.sum u).trees u.test (.app .inl (.app .inl .identity))
```

## One pair versus all pairs

[ReflectedMatching](../Hstar/Oracle/ReflectedMatching.lean) separates
two uses of [witness retention](witness-reflection.md). Let `M` contain
finite programs and be closed under application. Assume it contains
the two enumerators and the two edge tests. It need not contain the
data equality tests.

* `Matching.reflected_pair` assumes both starting points in `M`. If
  `M` retains witnesses to solvable equations (rank zero), any bisimilar
  pair has a bisimulation witness in `M`. The equation also carries the
  separating observer for the nonzero test.
* `Matching.reflected_similar` assumes retention at rank one. One predicate
  in `M` then has support exactly the greatest bisimulation on **all**
  pairs, including points outside `M`. `Matching.reflected_generated`
  gives the analogous least generated set for any two raw graph programs.

These are sufficient conditions. The second proof establishes existence
in the ambient completion first (`Matching.maximum_exists`). The least
fixed point has a completed zero-set name. Its support is largest among
solutions. [Reflection.maximumCheck_at](../Hstar/Oracle/SupportReflection.lean)
tests that property using the goal enumerator. Retention transfers a
witness for this check to the collection. A standalone calculus would
still need an existence principle or a separate derivation of existence.

## An application

[Insertion trees](insertion-sets.md) give an extensional finite set
model in which the edge test and the induction operator share one scan.
