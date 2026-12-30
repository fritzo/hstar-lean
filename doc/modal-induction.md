# Algebraic termination rules on completed programs

Universal closure already computes reflexive transitive closure on
normalized graph programs. Two further rules derive total induction for
a union under quasi-commutation and for a relation whose nonempty paths
are covered by two terminating relations. All results below are Lean
theorems in `Hstar.Observation.Completion.Kernel`.

[Induction at an arbitrary projection](projection-algebra.md) generalizes
the path and composition laws to all idempotents and explains which
join arguments need more structure.

## Where the graph algebra lives

Normalization makes graph inclusion equivalent to program comparison.
Use the notation of [inductive reflection](inductive-reflection.md).
Write `P` for the zero-set projection, `D f = P ∘ f ∘ P` for normalization,
`f * g = f ∘ P ∘ g` for product, `⊔` for join and `≤` for observational
order. Write `F` for the operation on subsets of natural numbers represented
by `f`. The notation `Box f R` means that a vertex belongs to `F X` exactly
when all its successors under the directed relation `R` belong to `X`.

[ModalOrder](../Hstar/Oracle/ModalOrder.lean) proves the following distinctions.

* `operator_inter` gives preservation of all nonempty intersections.
  The empty intersection is the full set. A permanently failed row can
  prevent its preservation.
* `box_iff` identifies preservation of the full set with existence of a
  graph presentation. The graph is unique. Every program with `Total f`
  passes this test.
* `Box.order` identifies inclusion of the two graphs with `D f ≤ D g`.
  Raw order `f ≤ g` suffices. The converse fails even for two constants
  returning tests with the same empty extent (`normalization_needed`).
* Join is union, product is path composition in left-to-right order, the
  least behavior is the empty graph and identity is the diagonal graph.
  Theorems about this algebra observe only the represented sets.

## Paths from a familiar closure

One application of the universal closure combinator `V` suffices.
Define `paths f = V (D f)` and `positive f = f * paths f`.
[ModalClosure](../Hstar/Oracle/ModalClosure.lean) proves that on input
`X`, the first program represents the greatest subset `Y` of `X`
with `Y ⊆ F Y`. This follows from leastness of closure in program order
and the order reversal of zero sets. For graph programs the result
requires membership in `X` along every finite path including length zero.
Adding one step requires membership along every nonempty path.

`total_positive` proves that `Total (positive f)` is equivalent to `Total f`
even when rows can fail. It uses the greatest-subset property directly.

## Combining termination proofs

Both rules use two positive induction premises and one comparison.
[ModalTermination](../Hstar/Oracle/ModalTermination.lean) checks them
for arbitrary completed programs. A raw comparison can replace any
displayed comparison of normalizations by `step_mono`.

Given `Total f` and `Total g`, each row is a sufficient rule.

| Comparison | Consequence | Lean theorem |
|---|---|---|
| `D (g * f) ≤ D (f * g)` | `Total (f ⊔ g)` | `Total.commute` |
| `D (g * f) ≤ D (f * paths (f ⊔ g))` | `Total (f ⊔ g)` | `Total.quasi` |
| `D (positive t) ≤ D (f ⊔ g)` | `Total t` | `Total.cover` |

The first two rules are motivated by the well-founded union theorem in
[Termination in Modal Kleene Algebra](https://opus.bibliothek.uni-augsburg.de/opus4/files/252/TB_2004_04.pdf).
Let `X` be the least fixed point for the union. It is invariant along
all paths of the union. Quasi-commutation therefore makes `F X` invariant
under the second graph. Induction for that graph proves that membership
in `F X` implies membership in `X`. Induction for the first now finishes.

The third rule checks a two-relation transition invariant. On a proposed
infinite path, every tail has a vertex with no successor in that tail
under the first graph. Among all such positions take a sink for the
second graph. Choose a later position of the same kind. Neither graph
covers the pair, contradicting the comparison. This proof needs no
formalization of the general infinite Ramsey theorem.

[ModalExamples](../Hstar/Oracle/ModalExamples.lean) tests commutation on
lexicographic order on pairs of natural numbers. One relation decreases
the first coordinate and may reset the second arbitrarily. The other
decreases only the second. Both have natural-number ranks. Moving the
reset first is possible by choosing an intermediate second coordinate
one larger than the target. The example proves existence of completed
graph programs. It gives no finite size bound on their representations.

## Using termination to select rules

[Alternative induction rules](rule-induction.md) reduce generation by
a choice of rules to one termination test and one order comparison.
The comparison ensures that routing to a rule can recover the goal.

## Review

Build the example and replay the termination proofs with these commands.

```sh
lake build Hstar.Oracle.ModalExamples
lake env leanchecker Hstar.Oracle.ModalTermination
lake test
```
