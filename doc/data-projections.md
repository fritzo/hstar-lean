# Predicate projections for branching data

An enumerator and one equality test suffice to construct the predicate
projection used in [induction at a retract](projection-algebra.md).
Products, disjoint sums and finite binary trees preserve both programs.
These constructions have explicit finite terms and require no numbering
of the carrier. Lean names below are in `Hstar.Observation.Completion`.

## The interface

Two laws identify the observations a projection retains. For an index
type `A`, let `x i` be the program representing index `i`. Write `BOT`
for the least behavior, `≤` for observation order, and `Z p` for the set
of indices where `p (x i) = BOT`. A program `P` satisfies `Normalizes` when

* `Z (P p) = Z p` for every program `p`.
* `P p ≤ P q` exactly when `Z q` is included in `Z p`.

These laws imply idempotence and compatibility with join, since the zero
set of a join is an intersection. [PredicateSpace](../Hstar/Oracle/PredicateSpace.lean)
adds the semantic requirement that every subset of the index type occur
as a zero set. Then a normalized operator acts on sets, and totality
means its least fixed point contains every index (`PredicateSpace.total_iff`).
A different representation of the same points can use this interface
without the following recipe.

## A finite implementation

The two input programs in [DataPrograms](../Hstar/Oracle/EnumeratedProjection.lean)
are an enumerator `E` returning the join of the callback on all points and a
curried equality test `T`. On points, `T` gives identity on equal inputs and
`BOT` on distinct ones. Its behavior elsewhere is unrestricted. With `DIV`
mapping zero to zero and every other input to the greatest behavior, use

```
P p x = E (fun y => T x y (DIV (p y)))
```

The equality test selects one summand at a data point. On arbitrary
inputs, monotonicity of each summand gives the global order law.
`DataPrograms.normalizes` verifies both laws. Individual selectors already
suffice to realize arbitrary subsets in the completion. This recipe asks
for a **uniform** test to produce one finite projection from finite inputs.
It does not give a finite name for every subset.

[DataTerms](../Hstar/Oracle/DataTerms.lean) gives actual term constructors
and denotation proofs. The singleton starts at any supplied program.
Products test both coordinates. Sums inspect the tag before comparing
payloads. The recursive test for [trees](../Hstar/Oracle/TreePrograms.lean)
compares two leaves by the given alphabet test, rejects mismatched tags
and compares both children at a fork. The alphabet can itself be a
constructed type. The earlier split successor systems remain available
through `DataPrograms.iterates`.

## Cost of the displayed spellings

Exact subterm sharing makes an especially large difference for repeated
types. The first three numeric columns count application nodes in the
expanded terms. The last counts distinct application subterms of the
projection by literal syntax. Here `u` is the singleton at identity.

| Data | Enumerator | Test | Projection | Distinct |
| --- | ---: | ---: | ---: | ---: |
| u | 66 | 4 | 1095 | 84 |
| u + u | 941 | 1281 | 3247 | 116 |
| Trees u | 2411 | 4239 | 7675 | 168 |
| Trees u × Trees u | 5311 | 10217 | 16553 | 174 |
| Trees (u + u) | 3286 | 5516 | 9827 | 181 |

These are counts for one translation. They measure neither minimal term
weights nor proof yield under saturation. Reproduce them by saving the
following as a Lean file and running `lake env lean` on it after
`lake build Hstar.Oracle.DataTerms Hstar.Diffusion.LeafEdit`.

```lean
import Hstar.Oracle.DataTerms
import Hstar.Diffusion.LeafEdit
open Hstar Hstar.Observation.Completion
def apps : Term → List Term
  | .app f x => .app f x :: (apps f ++ apps x)
  | _ => []
def report (p : DataTerms) :=
  (p.enum.appCount,p.test.appCount,p.project.appCount,(apps p.project).eraseDups.length)
def u := DataTerms.one .identity
#eval report u
#eval report (u.sum u)
#eval report u.trees
#eval report (u.trees.prod u.trees)
#eval report (u.sum u).trees
```
