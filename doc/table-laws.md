# A complete implication search on nine laws

Seventeen single-conclusion Horn clauses suffice for all implications
among nine elementary laws of monotone Boolean tables. No smaller
basis on these same atoms suffices. Every failed implication has a
counterexample on three Boolean coordinates. Each such map is
implemented on the eight named inputs by a finite program.

This is a study of **how to choose the algebraic consequences** of a
theory. It does not bound the number of clauses needed for arithmetic.
The method follows the [Equational Theories Project](https://teorth.github.io/equational_theories/)
in separating discovery from checking proofs and countermodels.

## Which implications?

Take a monotone endomorphism `p` of any Boolean algebra, such as a
transformation of sets ordered by inclusion. Use union and intersection
notation for join and meet. The letters identify the nine statements
in [Law](../Hstar/Oracle/TableLaws.lean) and the search script.
Variables `x,y` range over all elements.

| Letter | Law | Condition |
| --- | --- | --- |
| E | extensive | `x ≤ p x` |
| D | reductive | `p x ≤ x` |
| I | idempotent | `p (p x) = p x` |
| U | compatible with union | `p (p x ∪ y) = p (x ∪ y)` |
| M | compatible with intersection | `p (p x ∩ y) = p (x ∩ y)` |
| J | preserves union | `p (x ∪ y) = p x ∪ p y` |
| A | preserves intersection | `p (x ∩ y) = p x ∩ p y` |
| Z | strict | fixes the least element |
| T | preserves the greatest element | fixes the greatest element |

The premises are any subset of these laws, and the conclusion is
any one law. Of the 4,608 choices including trivial implications,
[the script](../scripts/table_laws.py) counts 3,520 valid ones and
71 distinct closures of sets of premises. [complete](../Hstar/Oracle/TableComplete.lean)
and `transfer` justify using the three-coordinate cube even for infinite
Boolean algebras. This does not assert that every closed set of
premises is the exact list of laws of a map on that cube.

## The basis

The positive implications come in dual pairs, with one shared rule.
A string to the left of an arrow means the conjunction of its letters.

```text
E   → T        D   → Z
U   → I        M   → I
IJ  → U        IA  → M
EI  → U        DI  → M
DU  → J        EM  → A
DU  → A        EM  → J
DJ  → I        EA  → I
DUT → E        EMZ → D
ED  → I
```

The main shortcut is a representation theorem. If a map is
reductive and satisfies U or J, it is intersection with its value
on the greatest element. Indeed, write `1` for that element and
`y` for the complement of `x`. Under U, `p 1 = p (p x ∪ y) ≤ p x ∪ y`.
Under J the same bound follows by preserving union. Intersect
with `x` for one inclusion. Monotonicity and reductivity give the
other. The dual statement characterizes union with a constant.

## Two different kinds of witnesses

Twelve actual maps suffice to refute all remaining implications.
For each proposed conclusion take the maximal sets of true laws of
counterexamples found by enumeration. [TableExamples](../Hstar/Oracle/TableExamples.lean)
checks the maps in Lean. The proof of completeness shows that if a
set of laws closed under the displayed rules omits a conclusion,
one of those maps satisfies every law in the set while omitting
that conclusion.

The [lower bound](../Hstar/Oracle/TableMinimum.lean) uses 17
deliberately invalid assignments of truth values to laws. Any
equivalent basis has to reject each assignment. For every pair,
there is a closed assignment containing their intersection and
contained in their union. A single clause rejecting both would
have all its premises true in that closed assignment and its
conclusion false there. Hence each assignment costs a different
clause. This argument allows arbitrary premises on the nine atoms.
Auxiliary predicates would change the optimization problem.

## The representation boundary

The [compiler](../Hstar/Oracle/TableProgramsCube.lean) implements
every monotone operation on three bits by splitting on successive
input coordinates. Write `0` for the least program `BOT` and `1` for
the identity program. On these two values application is conjunction
and join is disjunction. For each monotone bit function `f`, fixing
all but a single input `x` gives `f x = f 0 ∪ (x ∩ f 1)`.
Triples are nested pairs. `counterexample` checks the reduction
with finite terms on exactly the named inputs.

This choice has a price. [TableCorners](../Hstar/Oracle/TableCorners.lean)
proves that there is no program projecting the entire completion
onto just these eight codes. More generally, take the two endpoints
`p BOT` and `p TOP` of any program image, where `TOP` is the greatest
behavior. For any program of two arguments, its result at both
upper endpoints equals the join of the two results at mixed
endpoints. Thus no program computes meet on the endpoints unless
the image is constant. The proof lifts the
[two-variable identity](../Hstar/UniversalAdditivity.lean) to the
completion. The distinction matters when choosing between generated
inputs and retracts as a foundation.

```sh
python3 scripts/table_laws.py
lake build Hstar.Oracle.TableMinimum Hstar.Oracle.TableProgramsCube Hstar.Oracle.TableCorners
lake env leanchecker Hstar.Oracle.TableMinimum Hstar.Oracle.TableComplete Hstar.Oracle.TableProgramsCube
```
