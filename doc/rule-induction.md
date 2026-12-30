# Alternative induction rules by one comparison

Two graph programs suffice for countably many alternative rules per goal,
each with countably many premises. One graph connects rules to premises,
the other connects the same rules to conclusions. Their comparison tests
closure. A three-variable inference lets a search engine prove generation
using ordinary [total induction](modal-induction.md) and one inequality.
The Lean names here are in `Hstar.Observation.Completion.Kernel`.

## Where the existential quantifier went

A set is closed precisely when every enabled rule has all its conclusions
in the set. Let `a` list premises and `b` list conclusions. For a set `X`
of natural numbers, write `A X` and `B X` for the sets of rule indices
whose premises and conclusions respectively are all in `X`.
The programs have the graph semantics of `Box`. Write `P` for the
zero-set projection, `D f = P ∘ f ∘ P` for normalization, `∘` for
composition and `name X` for the canonical program whose zero set is `X`.
The following are equivalent.

* Whenever a rule has all its premises in `X`, all its conclusions lie in `X`.
* `A X ⊆ B X`, where `⊆` denotes inclusion.
* `D b (name X) ≤ D a (name X)`, where `≤` is observational order.

The order is reversed because more zeros mean less information.
Forward relational image along the conclusion graph is left adjoint to
`B`. Apply that image to `A X` to obtain the one-step operation
`infer`. A goal appears if **some** rule concludes it and **every**
premise of that same rule is in `X`. Moving the image across inclusion
eliminates the existential quantifier from the closure test.

[RuleInduction](../Hstar/Oracle/RuleInduction.lean) proves the adjunction,
the closure equivalence and the exact expressiveness result
`alternatives_iff`. These operations are precisely those specified by a
countable list of alternative sets of required inputs at each output.
The existence direction uses completed programs. It gives neither finite
representations for arbitrary relations nor all monotone set operations.

## A small rule for search

A successful choice of rules reduces generation to one termination problem.
Write `f * g = f ∘ P ∘ g` for product, `I` for identity and `BOT` for
the least behavior. `Generates a b p` says that every closed set contains
the zero set of `p`. It expands to one `NoRoot` judgment, meaning that
an equation has no solution. Setting `b = I` and `p = BOT` recovers
`Total a`. This last judgment means that the least fixed point of
the operation represented by `a` is the full set.

For a proposed routing program `l`, the following is a sufficient rule.

```text
D I ≤ D (l * b)       Total (l * a)
-----------------------------------
         Generates a b BOT
```

For graphs, routing a goal to a rule and following a conclusion must be
able to return to that goal. Routing to a rule and following a premise
must terminate. The sufficient rule holds even for programs with failed
rows. `Generates.fire` uses the same comparison to advance a partial
derivation with target `p` to target `D (l * a) p`.
`Generates.weaken` permits dropping required premises and adding conclusions.

[RuleStrategy](../Hstar/Oracle/RuleStrategy.lean) also proves necessity
when the conclusion program has graph semantics. For each goal choose
one rule enabled at its first stage of generation in the transfinite
least fixed point construction. Represent this choice by a graph.
Induction on stages proves totality of the resulting premise graph.
The route obtained by this proof can be noncomputable. A finite route
supplied by search needs only the displayed checks. The ordinal stages
do not occur in the rule.

## Witnesses for least solutions

Retaining rank-one witnesses suffices to name these least fixed points.
[ReflectedInduction](../Hstar/Oracle/ReflectedInduction.lean) covers a
wider class. For any satisfiable comparison of two programs on canonical
names, the solutions are closed under nonempty intersections. Test a
candidate by checking it solves the comparison and every other solution
contains it. The first part is an equation. The second uses implication
and a fused universal binder. The whole test has rank one.

Under [witness reflection](witness-reflection.md) at that rank, the
canonical least solution belongs to any application-closed collection
containing the finite constants and the two programs
(`reflected_minimum`). This specializes both to ordinary induction
(`reflected_lfp`) and to alternative rules (`Box.reflected`).
The claim is non-uniform. No least fixed point combinator has been assumed.

## A finite example and its cost

Precomposition on tests gives direct image on conclusions.
[RuleProjection](../Hstar/Oracle/RuleProjection.lean) proves this for
any program computing a map on Scott numerals. Projecting a paired index
onto its first coordinate implements existential quantification over the
second (`box_left`, `infer_left`).

For a smaller example use `I` for premises and the constant map to zero
for conclusions. Rule number `i` requires `i` and concludes zero.
The one-step operation sends the empty set to itself and every nonempty
set to the singleton containing zero. No single program on normalized
zero sets represents that operation. The images of the disjoint singleton
sets containing zero and one intersect, but the image of their intersection
is empty (`collapse_not_operator`). This separates one-step operations.
The least fixed point of this particular example is empty.

The conclusion program sends a test `p` to the constant test returning
`p K`, where the constant combinator `K` is also Scott zero.
Write `B` for composition, `C` for exchange and `S` for substitution.
Application associates to the left. The counts expand all derived
combinators into the raw calculus of substitution, constants and join.

| Equivalent conclusion programs | Application occurrences | Distinct application subterms including the premise program |
|---|---:|---:|
| `C B (K K)` | 123 | 32 |
| `S (K K) (S I (K K))` | 8 | 7 |

`compactCollapse_exact` proves equality on all inputs and `collapse_cost`
checks the occurrence counts. Distinct subterms count exact syntax sharing
only. Costs can change substantially if composition and exchange are
primitive. These measurements exclude the expansion of `Generates` and
the work of saturating an equivalence graph.

## Which routes are easy to find?

Constant routes made the largest difference among the small additions
tested here. [An exhaustive census](../scripts/rule_strategies.py)
uses the same finite index set for rules and goals. Both graphs are
arbitrary labelled binary relations on that set, including loops and
empty rows. Starting with no goals, fire enabled rules until stable.
Then count how many of the successful pairs have a route passing both
strategy premises in each family.

| Route family or population | Two vertices | Three vertices |
|---|---:|---:|
| All pairs of graphs | 256 | 262,144 |
| Pairs generating every goal | 41 | 28,741 |
| Identity route | 12 | 1,600 |
| Products of length at most one | 19 | 2,945 |
| Products of length at most two | 19 | 3,571 |
| All products | 21 | 4,711 |
| All unions of products | 23 | 6,595 |
| Constant functions alone | 31 | 12,097 |
| All unions of products allowing constants as factors | 39 | 20,149 |
| Converse of the conclusion graph alone | 23 | 4,711 |
| All permutations | 23 | 8,437 |
| All functions | 41 | 28,741 |

Products use the two graph relations and include the empty product,
identity. A constant function sends every goal to the same rule.
Each row counts distinct graph pairs, regardless of how many routes
work. Rows overlap. Enumerating all functions checks the existence
theorem on these examples. For unions, distributivity suffices to
enumerate sums of words. A cyclic premise relation stays cyclic when
adding edges, so the script prunes those partial sums.

These populations give equal weight to labelled graphs. They heavily
reward a rule with no premises concluding every goal, and they allow
an unbounded number of products. The experiment measures expressibility
of certificates in a small algebra. It does not measure how many proofs
fit in a saturated graph or what probability a term generator assigns
to these routes. A useful next comparison would weight finite programs
by actual search cost and report coverage separately for goals requiring
several rounds of inference.

## Review

Build and replay the main arguments with these commands.

```sh
lake build Hstar.Oracle.RuleStrategy Hstar.Oracle.RuleProjection
lake env leanchecker Hstar.Oracle.RuleStrategy
lake env leanchecker Hstar.Oracle.RuleProjection
lake test
python3 scripts/rule_strategies.py
```

To reproduce the last column, run the following with `lake env lean`.

```lean
import Hstar.Oracle.RuleProjection
open Hstar Hstar.Observation.Completion.Kernel
def apps : Term → List Term
  | .app f x => .app f x :: (apps f ++ apps x)
  | _ => []
def report (t : Term) : Nat × Nat × Nat :=
  (t.appCount, (apps t).eraseDups.length, (apps t ++ apps .identity).eraseDups.length)
#eval report collapseTerm
#eval report compactCollapse
#eval report .identity
```

## Bisimulation

The [typed matching construction](matching.md) uses distinct types of
rules and goals. It reads the same comparison on supports and removes
both projections from the compiled check.
