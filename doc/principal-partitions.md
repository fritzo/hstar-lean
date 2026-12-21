# Principal partitions and small witnesses for joins

Two finite questions arise when checking an untyped program. Which type
variables must coincide? How many alternatives can be needed to exhibit
a failed comparison? Both results below concern concrete contextual H*
behaviors. The source computation may be infinite.

## Splitting a prenex cast

Take a simple arrow type `t` with atoms indexed by `Fin n`. Write `T` for
`Hereditary.prenexRaw t`, and `T[p]` for the cast after replacing each
atom i by p(i). Each distinct label binds one independent admissible pair.
All occurrences of a label share the pair.

Suppose p and q jointly distinguish the atoms. Then

```text
T x = tagUp (mapAtoms p t) (T[q] x)
T   = T[p] ∘ T[q] = T[q] ∘ T[p]
T x = x  iff  T[p] x = x and T[q] x = x
```

These are `prenexRaw_split_tag`, `prenexRaw_split` and
`prenexRaw_split_fixed` in [SplitTags](../Hstar/Hereditary/SplitTags.lean).
Exchange p and q for the other composition order.

For example, split four atoms into two bits.

| Atom | p | q |
|---|---|---|
| a | 0 | 0 |
| b | 0 | 1 |
| c | 1 | 0 |
| d | 1 | 1 |

The type `(a → b) → (c → d)` can be checked independently at
`(0 → 0) → (1 → 1)` and `(0 → 1) → (0 → 1)`. Checking either alone
can miss an identification. For k ≥ 2 atoms, any injective binary encoding
gives ceil(log₂ k) checks. Alternatively, peel off one bit at a time with
the first equation, ending with a one-atom cast. A tag action uses fixed
Scott injections and projections. The number of layers alone gives no
runtime guarantee.

**Proof idea.** On a finite Böhm tree, first repair the erased type using
[prenex readback](../Hstar/Hereditary/PrenexCoverage.lean). At a variable
head, two stacked projections recover the payload precisely when both
bits match. Either mismatch yields TOP, which the outer projection
preserves. Mutual induction on long forms and their heads handles arrow
domains in reverse order. This proves the lower bound on finite inputs.
Approximation in the context applying the original cast lifts it to all
inputs. For the upper bound, each coarser cast lies below T by restricting
assignments, each tag action lies below its cast, and T is idempotent.

The hypothesis about the common arrow shape matters. This argument leaves
mixed shapes, free payload slots and recursive type codes open.

## Inferring equalities between atoms

Fix a behavior x and a shape t. Index the leaves separately, or use the
same index several times to require sharing. Call p accepted when
`T[p] x = x`. This is semantic membership. It allows partial values and
TOP and makes no totality claim.

In [Principal](../Hstar/Hereditary/Principal.lean), `Accepts.coarsen`
allows any further identifications. Conversely, `accepts_pair_iff` says
that pairing labels computes the common refinement of two accepted
partitions. For each pair of indices that can be separated, choose one
accepted labeling that separates them. There are only finitely many
pairs, even though the alphabets are unbounded. Combining those
labelings with any initial accepted labeling proves
`exists_principal_partition`.

```text
If some labeling is accepted, there is an accepted p such that
  q is accepted  iff  ∀ i j, p i = p j implies q i = q j.
```

Any two such p induce the same equivalence relation by applying the
criterion in each direction. The one-atom labeling supplies the initial
witness exactly when any labeling works. With this premise,
`accepts_iff_coordinates` covers even the empty family of bits for one
atom.

### Executable queries

Store a list of accepted binary labelings. Each index has a column of
bits. The executable `sameClass` compares two columns. `checkLabels`
requires a nonempty list and checks that equal columns get equal query
labels. For example, the following two rows distinguish three classes.

```lean
import Hstar.Hereditary.Principal
open Hstar.Hereditary

def cuts : List (Fin 4 → Fin 2) :=
  [fun i => if i.val < 2 then 0 else 1,
   fun i => if i.val = 3 then 1 else 0]

#eval checkLabels cuts (fun i => if i.val < 2 then 0 else i) -- true
#eval checkLabels cuts id                                    -- false
#eval checkLabels [] (id : Fin 4 → Fin 4)                    -- false
```

* `checkLabels_sound` needs only certified positive rows. In this mode
  false means more evidence may be needed. Once the list is nonempty,
  discard any new row that splits no existing class. At most n − 1
  strict refinements follow the first row.
* `checkLabels_iff` assumes the list contains exactly the accepted binary
  labelings. For any accepted q, the cut isolating the label q(i) is a
  coarsening of q. These cuts separate all pairs that q separates.
  This proves completeness, including rejection when the list is empty.

The table can have exponentially many candidate rows. These results
do not decide arbitrary H* equalities. They let an implementation reuse
each proved equality across many queries.

## How many alternatives matter?

[JoinDegree](../Hstar/JoinDegree.lean) defines `JoinDegree k f` by
quantifying over finite sets S of behaviors and arbitrary bounds z.

```text
f (join S) ≰ z  implies  ∃ U ⊆ S, |U| ≤ k and f (join U) ≰ z.
```

Equivalently, the output is the least upper bound of the outputs on
these small subsets. Monotonicity gives one direction and the definition
gives the other. The empty subset is allowed. Degree one is exactly
binary join preservation, with no strictness requirement
(`joinDegree_one_iff`).

`JoinDegree.separate` additionally supplies a finite argument stack that
succeeds on the small output and fails on z. Taking z to be the original
input and f an extensive cast isolates a reason for failed membership.
The stack is finite, but establishing its failure on z can require a
divergence proof. The theorem bounds the number of alternatives, leaving
stack length and proof search unbounded.

### One pair for every observation

The raw Boolean cast BOOOL preserves joins and has range BOT, K, F, J,
TOP with J = K ⊔ F. In any nonempty family of cast outputs, select TOP
if present, otherwise J if present, otherwise representatives for K
and F whenever available. Duplicate an available member if needed.

`rawBoool_pair_of_cover` lifts this to any nonempty family below x
covering every successful argument stack of x. Finite-observation
continuity through BOOOL ensures that the two selected inputs together
give exactly BOOOL x. The same pair works for every subsequent consumer,
including those that duplicate their input.

For A the callback instances form such a cover. Thus
`rawBoool_aConstructor_pair` gives admissible (r,s) and (t,u) with

```text
BOOOL (A f) = BOOOL (f r s ⊔ f t u).
```

Keep the two instances intact. Joining the retractions and sections
independently could introduce inadmissible combinations. The pair can
depend on f. The result gives no uniform search bound for finding it.

Finally `joinDegree_comp_rawBoool` gives degree at most two for any
consumer after BOOOL. BOOL absorbs a preceding BOOOL by the intersection
laws. It fixes K and F separately but sends their join J to TOP. Hence
its degree is exactly two (`boolCast_degree`). Applying both sides to
BOT and BOT distinguishes TOP from J.

[Join degrees and finite witnesses](join-degrees.md) generalizes these bounds
to polynomial signatures and gives a counterexample with one payload field.

## Review

From the project root, run

```sh
lake build Hstar.Hereditary.Principal Hstar.JoinDegree
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Hereditary.Principal
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.JoinDegree
lake test
```

The first replay includes SplitTags. The headline statements and axiom
lists are pinned in [Test/Headlines.lean](../Test/Headlines.lean).
