# From programs to full second-order arithmetic

We have a finite proof translation from [full second-order arithmetic](source-arithmetic.md)
to [eleven positive Horn clauses](eleven-clauses.md) over a
[program algebra](background-laws.md). A Horn clause infers one fact
from a conjunction of premises. There is **one unary predicate**.
[Two variables per added clause](two-variables.md) suffice.
All other expressions are programs built from application, substitution
`S`, constant formation `K` and join `J`. No new binary symbols are needed.
The remaining design question is which presentation makes useful
consequences easy to discover in a growing graph of program equalities.
See [the goals of the project](ethos.md). For the annihilator candidates,
start with the [working specification](working-theory.md). It includes
the exact rule lists, signed extensions and concrete proof replays.

## Two candidates to compare first

The main choice is what it means to name a collection of programs.
Both candidates keep the ten common rules for logic and induction.
Neither requires a type of numbers in any rule.

| Candidate | What existence gives for a predicate Q | Membership in the arithmetic translation | Added clauses |
| --- | --- | --- | ---: |
| [Local joins](local-joins.md) | An upper bound exact at exposed points | `x ≤ p` | 11 |
| [Annihilators](annihilators.md) | A program detecting the tests vanishing everywhere on Q | `p x = BOT` | 12 |

Here `x` is a datum, `p` a set name, `≤` observation order and `BOT`
the least behavior. The first candidate uses the existing order, written
as equality after joining. The second has a short existence law and uses
only application and a zero test for membership. It needs one extra
separation law. Deleting it loses the translated assertion that the
set of nonzero numbers exists, even with feedback to program equality.
The [countermodel](separation-deletion.md) also works for
[both two-variable variants](../Hstar/Oracle/FoldPairDeletion.lean).
This separates specific proof systems at a particular statement. Other
translations remain open.

Two alternatives give useful controls. [Carrier equations](carrier-equations.md)
supply the domain explicitly. [Double orthogonality](orthogonality.md)
expresses membership by applying a test to a boxed point, the program
passing that point to its argument. The [four lists](../Hstar/Oracle/SingleLists.lean)
use the same logic and each admits arithmetic.

## What to check

The lower bound and the intended meaning are separate results. Names
below are relative to `Hstar.Observation.Completion.Reflection`.

1. [Source syntax and proofs](source-arithmetic.md) specify classical
   natural deduction with the eight arithmetic axioms, set induction
   and unrestricted comprehension with parameters. A proof with no
   undischarged assumptions may still have free variables.
2. [Three program shapes](flat-logic.md) represent equality, conjunction
   and rejection of every witness. A sequent is one unary fact on the
   pair of its two sides. This removes rank calculations. The
   [fixed point rule](fixed-point-induction.md) compares two runs of a
   recursive program. A [callback](loop-streams.md) uses this comparison
   to recover data induction. The arithmetic interpretation chooses a
   Scott representation here. The [polynomial construction](callback-datatypes.md)
   recognizes more general data in the completion.
3. [FoldPair.local_of_algebra and FoldPair.vanish_of_algebra](../Hstar/Oracle/FoldPairTransfer.lean)
   apply in **any** combinatory algebra passing the background checklist,
   with any predicate closed under the indicated clauses on ground
   substitutions. The translation requires no equality export.
4. [FoldPair.localJoin_arithmetic and FoldPair.vanish_arithmetic](../Hstar/Oracle/FoldPairModel.lean)
   use literal lists with computation for `S,K`, [six closed equations](short-basis.md)
   and one [equality export](mixed-equality.md) in addition to the unary
   clauses. The resulting counts are 20 and 21 above ordinary congruence.
   Every source theorem has a finite deduction. The converse proved here
   is truth at every assignment of numbers and **all** subsets of numbers.
   Whether every translated theorem has a source proof is open.

```sh
lake build Hstar.Oracle.FoldPairModel Hstar.Oracle.FoldPairDeletion
lake env leanchecker Hstar.Oracle.FoldPairTransfer Hstar.Oracle.FoldPairModel Hstar.Oracle.FoldPairDeletion
```

## Next comparisons

The next experiment should distinguish the cost of finding a proof
from the cost of storing its conclusion. First audit the spelling of
each program and the [background equations](background-laws.md) in
the intended engine. Then run full saturation after each growth step,
allowing all new application nodes on available classes and all
merges. Use common initial grammar weights, fixed class budgets and
held-out mathematical families. Repeat with separately learned weights.

* Compare [two ways to read a pair](two-variables.md) to matching its
  components directly. The reconstructed version has exactly the same
  unbounded consequences under any further rules. A difference in
  discoveries there exposes an effect of finite resources.
* Compare [the single generator](eleven-clauses.md) to direct
  substitution, then add equality formation, ordinary substitution
  of equals and double negation elimination individually. The
  [classical substitution](classical-substitution.md) proof explains
  which intermediate terms the compressed presentation needs.
* Compare both existence laws on corresponding mathematical statements.
  Include recursion on trees, [finite sets](insertion-sets.md) and
  [unique fixed points](unique-fixed-points.md) alongside arithmetic.
  Track distinct consequences on common programs, especially equalities,
  order facts and consequences enabled by merges. Record occupied nodes,
  intermediate proof programs, time and memory separately.

There is no performance ranking yet. Earlier [fixed-node experiments](unary-reflection.md#finite-experiments)
and [syntax costs](sequent-costs.md) helped identify candidate terms.
They do not model full saturation on a growing carrier.

## Other research directions

Small axiom searches already have some complete answers in restricted
families. [Nine laws of Boolean tables](table-laws.md) have a minimum
basis of seventeen clauses on those atoms. [Composition words](word-invariants.md)
classify which single equations and inequalities force a fixed point
invariant. [Switch equations](switch-classification.md) admit a
three-path decision procedure for trees of arbitrary depth. None of
these results gives a lower bound of eleven for arithmetic.

The [Boolean center](boolean-center.md) of one interval of programs
realizes the full powerset by two equations, with join and composition
acting as union and intersection. A useful next question is whether
the logic of restrictions on this interval can supply short algebraic
consequences of comprehension. A second question is which parts of the
callback proof work uniformly for branching data in the finite calculus.

## Earlier presentations

The following results explain where the hypotheses of the current
presentation came from. They also give alternatives when different
intermediate programs are available.

The [callback presentation](loop-arithmetic.md) gives the
[full arithmetic translation](source-arithmetic.md) with one unary
predicate, thirteen Horn clauses and six closed equations in the Scott
instance. Any locally decoded orbit takes at most two more equations.
The same program compares outputs of loops and recognizes data. The
membership test can be ordinary order.

The preceding [iterator presentation](iterator-clauses.md) translates proofs of
[full second-order arithmetic](source-arithmetic.md) using thirteen
positive Horn clauses, one unary predicate and ordinary program
equations. [Seventeen clauses](ground-clauses.md) use two unary
predicates and store the rank operations. The polynomial version
of either presentation uses twelve closed equations beyond
application congruence and computation for substitution and constants.
Coverage of the datatype is one of those equations.

The preceding [guarded unary presentation](guarded-arithmetic.md) translates
every proof in the repository's full second-order arithmetic calculus.
It uses twenty positive Horn clauses above program conversion, two
unary relations and ordinary application. It requires no new binary
symbols. A [single guard equation](guarded-layers.md) suffices to use
any infinite certified finite polynomial datatype. It also supports
direct order rules for recursion on the whole datatype.

The [earlier unary presentation](unary-reflection.md) includes an
optional unary predicate `Known` for storing a theorem on its own key.
The [fixed-node experiment](unary-reflection.md#finite-experiments)
suggests trying direct order rules. It held the available applications
fixed and gives no estimate for full saturation.

The [binary presentation](binary-reflection.md) serves as a reference
calculus. Its eleven clauses for ranks reduce to
[four alignment clauses](twenty-clauses.md), and
[one fixed conclusion](existence-facts.md) expresses comprehension.
The unary rules recover the same unbounded entailments. The
[conversion audit](conversion-audit.md) separates fresh-variable
equational reasoning from ground saturation. The
[executable compiler](finite-sequents.md) supplies the endpoints.
Names below are relative to `Hstar.Observation.Completion.Reflection`.

## The algebra to keep

A single equation `P ∘ P = P` licenses the general rules for the
projection `P`. Here `∘` denotes composition, `≤` observation order and
`BOT` the least behavior. Write `Q` for another projection,
`D(P,Q,f) = P ∘ f ∘ Q` for normalization, and
`f *Q g = f ∘ Q ∘ g` for composition through `Q`.
Write `Total(P,f)` when every `x` satisfying `P x ≤ D(P,P,f) x`
satisfies `P x ≤ P BOT`. The following are checked Horn consequences
under the projection equations. A Horn rule infers one conclusion from
a conjunction of premises. A comma separates premises.

```
Total(P,g), D(P,P,f) ≤ D(P,P,g)                 => Total(P,f)
Total(P,f *P f)                                  => Total(P,f)
Total(P,f)                                       => Total(P,f *P f)
Total(Q,g *P f), D(P,Q,f) BOT = P BOT            => Total(P,f *Q g)
Total(P,f), P x ≤ D(P,P,f) x                     => P x ≤ P BOT
```

Rotation and squaring cost no chosen data representation. Binary union
deserves a separate policy. Even commuting normalized factors can fail
there for arbitrary projections. The [counterexample](projection-algebra.md#a-boundary-at-binary-join)
is a reason to distinguish general retracts from zero-set projections.

[Unique fixed points](unique-fixed-points.md) give a unary spelling of
the totality premise. It is equivalent to `UniqueFix D` together with
`D BOT = P BOT`, where `D = D(P,P,f)`. The same unary fact gives
fixed point fusion. On a presented datatype one particular scan
certifies uniqueness for every guarded recursion body.

For [presented datatypes](data-projections.md), the additional tests can
be shared. One example is the [membership scan](insertion-sets.md).
For two rule graphs, a *single* comparison checks inductive closure on
zeros and coinductive closure on nonzeros. The [matching compiler](matching.md)
shows when to remove the projections from this comparison. It needs
correctness of the raw graph programs on every input predicate.

## Separating inference from conversion

The [eighteen clauses](horn-reflection.md) now derive the reference
proof rules in a language with completed program indices. This includes
zero-set induction from predecessor totality and arbitrary ranked
induction by a separate existence scheme. All source derivations
translate, with open parameters. [Witness retention](witness-reflection.md)
alone supplies no missing existence principle.

The [finite instance](finite-sequents.md) now accounts for conversions
and checks the reduction with sixteen sequent clauses. The
[first space measurements](sequent-costs.md) cover guard choices,
rank alignment, totality and one use of comprehension.
A possible later restriction would supply existence
only for least solutions of comparisons between two graph programs.

## What local decoding buys

The [finite power set stages](program-sets.md#arithmetic-from-the-stages)
now pass the full translation. The same successor provably admits no
global decoder. [Guarded formation](../Hstar/Oracle/GuardedFormation.lean)
retains data membership while processing the recursive call and derives
case analysis from induction. The four closed data facts cover seed
formation, successor formation, decoding on data and one induction test.
Comprehension remains a separate clause.

The [shape construction](guarded-layers.md) gives a choice of two
guards. One enumerates actual constructor arguments. The other is
shared by all representations of the same shape and enumerates ordinary
trees. The latter also supports induction on images where constructors
forget their arguments. Mere enumeration of such images can hide a
failed induction step.
