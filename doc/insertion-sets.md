# Finite sets from one scan

One finite program on binary trees gives both membership induction
and the edge test needed for [bisimulation](matching.md). Quotienting
by bisimulation gives hereditarily finite sets. The resulting model
supports even power set, with all sets in the model finite.
Lean names below are relative to `Hstar.Observation.Completion.Insertion`.

The [program construction](program-sets.md) now realizes this quotient
inside the completion, with finite terms for extensional equality,
membership, enumeration and power set.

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

## Two concrete equations

Duplicate insertion preserves the set, while inserting into the empty
set changes it. The following file checks both conclusions all the way
down to `NoRoot` on a finite term. Run it with `lake env lean` after
building the modules above. The final theorem gives a completed solution
by negating exclusion. The proof does not compute a solution.

```lean
import Hstar.Oracle.InsertionTerms
open Hstar Hstar.Observation.Completion
open Insertion DataTerms Reflection

abbrev label := DataTerms.one .identity
abbrev alphabet := DataPrograms.one (value .identity)
def nilTree := Term.app .inl .identity
def onceTree := nodeTerm nilTree nilTree
abbrev twiceTree := nodeTerm nilTree onceTree
noncomputable def nilNode := Insertion.empty alphabet ()
noncomputable def onceNode := Insertion.add nilNode nilNode

theorem nil_ok : value nilTree = nilNode.val := by
  rw [nilTree,value_app]
  rfl

theorem node_ok {u v : Term} {x y : alphabet.Nodes}
    (h : value u = x.val) (k : value v = y.val) :
    value (nodeTerm u v) = (Insertion.add x y).val := by
  simp only [nodeTerm,value_app,value_comp,h,k]
  rfl

theorem once_ok : value onceTree = onceNode.val := node_ok nil_ok nil_ok

example : NoRoot (value (distinguish label nilTree onceTree)) := by
  rw [distinguish_at (spells_one .identity) nil_ok once_ok]
  intro h
  have he := congrArg members h
  unfold onceNode nilNode at he
  rw [members_add,members_empty] at he
  exact Set.notMem_empty _ (he.symm ▸ Set.mem_insert (obj nilNode) ∅)

example : ¬ NoRoot (value (distinguish label onceTree twiceTree)) := by
  rw [distinguish_at (spells_one .identity) once_ok (node_ok nil_ok once_ok)]
  exact fun h => h (add_idem nilNode nilNode).symm
```

## Syntax costs with membership edges

Membership edges use the tree equality test, so part of the saving from
removing projections is already shared with that test. Using the counting
method of [the matching comparison](matching.md#cost-of-the-two-spellings),
the projected comparison costs 169468 expanded application nodes and
251 distinct application subterms. The guarded comparison costs 68201
and 228 respectively. The following counts include the actual inputs
for each exclusion.

| Expression | Expanded | Distinct |
| --- | ---: | ---: |
| Scan | 1119 | 67 |
| Membership edge | 5359 | 117 |
| Empty against singleton | 107292 | 271 |
| Singleton against duplicate insertion | 108168 | 272 |
| Singleton against singleton of singleton | 108168 | 273 |

For reproduction, add `import Hstar.Oracle.InsertionTerms` to the
matching measurement file and replace its evaluations with the following.

```lean
open Insertion
def nilTree := Term.app .inl .identity
def onceTree := nodeTerm nilTree nilTree
def twiceTree := nodeTerm nilTree onceTree
def sizeOfTerm (x : Term) := (x.appCount, (apps x).eraseDups.length)
#eval sizeOfTerm scanTerm
#eval sizeOfTerm (memberTerm u)
#eval sizeOfTerm (distinguish u onceTree twiceTree)
#eval sizeOfTerm (distinguish u nilTree onceTree)
#eval sizeOfTerm (distinguish u onceTree (nodeTerm onceTree nilTree))
#eval countSyntax u.trees (memberTerm u) nilTree
```

The two duplicate-insertion inputs together contain only 49 distinct
application subterms. In this example a direct use of `add_idem` would
avoid introducing a much larger equation. Measuring the number of actual
proofs retained by a saturated database remains open.
