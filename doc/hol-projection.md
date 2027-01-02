# Higher-order logic in callable sets

The higher-order logic (HOL) source calculus is sound in the shared
callable set model without nested universes. Its computational layer shares the Lean
projection's arithmetic, lists and finite trace rules. Two selectors
suffice for Boolean extensionality. The diagonal of a product supplies a
computable type definition. Both examples have local proofs without
any set-theoretic assumption.

The theorems below live in `Hstar.Observation.Completion.HOL` unless
qualified. They range over the entire observational completion, including
elements without a finite program. The program language SKJ uses
substitution, constant formation and join.

## Source calculus

The [source calculus](../Hstar/HOL/Calculus.lean) is sound in every
callable set witness. `Derives.typed` proves that each conclusion has
Boolean type. `Derives.valid` proves the conclusion true at every
valuation satisfying the hypotheses. `Derives.callable` specializes this
to the membership witnesses used by the shared premise. `consistent`
uses the concrete witness to rule out a closed derivation of falsehood.

**Syntax.** In `Derives Γ H p`, the context `Γ` assigns simple types to
term variables, `H` lists Boolean hypotheses and `p` is the conclusion.
A term with `n` available variables has type `Tm n` and uses de Bruijn
indices, with index zero for the newest binder. Type variables have
their own indices. They range over arbitrary nonempty sets. The other
types are Booleans, individuals and arrows. Terms use variables,
application, abstraction, binary equality and the choice constant.
Abstraction expresses partial application of equality.

**Inference.** The ten HOL Light rules have the following presentations.
The source derivations are Lean data in a proposition. They introduce
no new axioms into Lean or rules into the target theory.

| Rule | Checked operation |
| --- | --- |
| `REFL`, `TRANS` | Reflexivity on a typed term and transitivity of equality |
| `MK_COMB` | Congruence for application, including the binary spelling of fully applied equality |
| `ABS` | Abstract on both sides of an equality while shifting every hypothesis past the fresh binder |
| `BETA` | Apply an abstraction and substitute its argument without capture |
| `ASSUME` | Use a typed Boolean hypothesis |
| `EQ_MP` | Transport truth across equality of Booleans |
| `DEDUCT_ANTISYM_RULE` | Discharge the two converse assumptions to conclude Boolean equality |
| `INST` | Substitute typed terms simultaneously in the hypotheses and conclusion |
| `INST_TYPE` | Substitute simple types throughout the context, hypotheses and conclusion |

Both instantiation rules allow additional hypotheses by list inclusion.
`Derives.weaken` derives ordinary weakening. Slots preserve variable
identity when type instantiation makes two types coincide.
`Tm.run_inst` and `Tm.run_types` prove the substitution laws for all
scoped terms, including terms under binders.

**Interpretation.** The [model](../Hstar/HOL/Model.lean) uses internal
sets and function graphs. `Sets.arr_mem` bounds the graphs by a power
set and applies separation. `Tm.named` proves that every abstraction
body has a definable graph using finitely many parameters. No assumption
places all the carriers in a common universe.

* `ETA_AX` uses equality of graphs on their domain. `Sets.bool_cases`
  identifies the two internal truth values as the subsets of a singleton.
* `SELECT_AX` infers that a predicate holds at its selected value given a
  witness. Selection on membership supplies one relation. Restricting it
  to a carrier's power set gives a graph. `Sets.coherent` proves that
  two such graphs agree on every common nonempty subset. If a predicate
  has no witness, choice uses the whole carrier. All choices stay inside
  the set model.
* `INFINITY_AX` is a closed term. `Tm.infinity_iff` proves it expresses
  exactly the existence of an injective self-map of individuals omitting
  a value. `Sets.infinity` supplies successor on the internal natural
  numbers, which misses zero.

**Definitions.** Both extensions use local binders. A constant receives
a fresh term slot and a defining equation. A type definition requires a
witness for its predicate. It introduces a fresh type slot and two term
slots with cancellation and range equations. `Extension.realize` proves
both equations using `Sets.typedef`. The old conclusion is shifted past
these slots, so the fresh names cannot escape. This presentation covers
scoped definitions. It has no persistent named signature or library parser.

**Worked derivations.** `Examples.selectUnique` proves that choice from
a singleton returns its element. `Examples.checked` instantiates the type
at Boolean functions and the term at identity under a binder.
`Examples.localIdentity` uses a local definition to exhibit a function
fixing truth. `Examples.fixedSet_checked` starts from a predicate `P`
and a witness `x` with `P x`. It uses the type definition to prove that
there is a self-map `f` for which `P` equals the predicate `f y = y`
on arguments `y`.

**Transfer boundary.** `Tm.emit` compiles a term into a membership
expression. `Derives.formula` proves the resulting formula true when
the term environment satisfies its context and assumptions and each
referenced slot denotes its specified carrier or choice graph. Closing
these parameters in a target sentence and deriving target validity for
arbitrary source proofs remain open. The local computational replays
below are independent of this compilation step.

## What can be exported

[Representation](../Hstar/HOL/Representation.lean) distinguishes
agreement on total inputs from equality at all fixed points of a cast.

* Write `a` for a Scott closure on inputs, `b` for the output cast,
  and `f`, `g` for programs. Application is left associative.
  `ARROW a b f x = b (f (a x))`. Assume every total input is fixed by
  `a`. By `arrow_iff`, equality of the two cast functions holds exactly
  when the cast outputs agree on total inputs **and** on the remaining
  fixed points. Given that extra agreement, `arrow_export` gives both
  directions of the sequent bridge.
* `K` selects the first argument, `I` is identity and `F = K I` selects
  the second argument. The Boolean closure fixes the least element
  `BOT`, both selectors, and the greatest element `TOP`. Only the two
  selectors represent total Booleans. In `unsafe_cast`, the constant
  `K K` and the branch `PAIR K K` return `K` on both selectors. On
  `BOT` they return `K` and `BOT` respectively, even after casting.
* The exact observer `table f = PAIR (f K) (f F)` records both outputs
  in a Church pair. It is `ZPUSH ZHD ZTL`, where `ZPUSH` pairs outputs
  pointwise and the two projections apply their argument to the two
  selectors. `boolean_export` checks raw outputs. `bool_arrow` compares
  tables after postcomposing with any output cast.

[Retraction](../Hstar/HOL/Retraction.lean) separates two kinds of
cancellation for a type definition (`typedef`). Let `r` abstract and
`s` represent a value. Write `∘` for composition.

* `SubtypeData` requires a nonempty total type. Abstraction maps the
  carrier into that type, representation maps it onto the predicate
  subset, and abstraction cancels representation on total inputs.
  `SubtypeData.range` identifies the predicate on the carrier with
  being fixed by `s ∘ r`.
* Global `r ∘ s = I` implies `PAIR r s ≤ A`, where `A` is the supremum
  of pairs satisfying `r ∘ s ≤ I` in the observation order. It also
  implies idempotence of `s ∘ r` and identifies its fixed points with
  the image of `s`. The weaker inequality permits the constant bottom
  retraction with identity section. It fails cancellation (`weak_only`).
* For the diagonal, `s = W PAIR` with `W f x = f x x` and `r = ZHD`.
  `diagonal_type` works over any inhabited total type. On a pair
  `PAIR x y`, the projection fixes the pair exactly when `x = y`
  (`diagonal_fixed`). `examples` replays Boolean extensionality,
  cancellation, and idempotence, each as native equality and validity.

## Rule audit

The examples need **zero additional primitive rules** for Boolean values,
functions or type definitions. The following inventory distinguishes
inherited facts from useful derived steps. `Z2SEQ p q` means entailment
from formula `p` to formula `q` in the second-order arithmetic layer.
`ZTRUE` is truth, `Z2VALID` is validity and `ZEQ` forms an equality.

| Source | Available operation | Consequence |
| --- | --- | --- |
| Combinatory equations | Application congruence, composition, identity, duplication and pair projections | Reduce the diagonal cancellation directly |
| Retraction theory | `r ∘ s ≤ I` implies `PAIR r s ≤ A` | The bound in `retract_export` already follows from admissibility |
| Closure theory | Action of `ARROW` and closure fixed points | Check the extra hypothesis in `arrow_export` |
| Five-tag formula theory | Native equality and closure facts exchange with validity, which exchanges with entailment from truth | `sequent` and `retract_export` use the existing equality formula |
| Derived, two program variables | Given `f K = g K` and `f F = g F`, equate the two tables | `boolExt` uses pair congruence |
| Derived, two program variables | Given `r ∘ s = I`, compose the equation under `s` and `r` | `projectTwice` equates the squared projection to the projection |

The [printer](../scripts/projection_rules.lean) selects the computational
layer with `--hol`. Relative to the five-tag theory its delta has one
application congruence shortcut, three trace rows, eight separation
bounds and one order reflection rule. The only named constant added
is `MACHINE`, the finite trace recorder. There are no new relations.
The eight bounds exclude equality with either order extreme through
three arguments by non-order tests. The two state-change presentations
are alternatives. The [trace audit](lean-projection-handoff.md) describes
the difference. The Lean delta adds just validity and four separation
bounds for `LEVELS`, the named eight-level assertion.

## What the global proofs use

The [shared premise](../Hstar/Projection/Representation.lean)
`Projection.Representation.linked` combines elementary program actions
and arithmetic with a callable model of Zermelo–Fraenkel set theory with
choice (ZFC), including Selection and Mixing. Both the numeral and list
decoders refer to the same membership witness. Its formula requires
zero nested universes and no recursion-stage assertion. The concrete
realization reuses the stronger model by forgetting these fields.

`inventory` and `sound` check all 33 clauses with this premise in the
binary interpretation. `no_false` rules out a proof of falsehood.
`inheritProof` translates any signed deduction into the Lean bundle
by deriving the shared premise there. This is inclusion of consequences.
The two checked lists differ at the closed premise.

`sum_replay` and `irrational_replay` use membership descent and export
the compact guarded equations. `list_replay` uses local trace induction.
These are target proofs. General proof transfer and local elimination
rules for a named HOL model remain separate work. The local
printer omits the global assumption, so its output alone carries no
claim of arithmetic completeness.

## Measurements and checks

The new examples use at most 16 distinct named applications. Costs in
bits use the probabilistic context-free grammar and the same 16,627-class
simplification sample as the [named costs](lean-projection-handoff.md).
`MACHINE` has weight 0.0019 before normalization. Counts share identical
subterms, while costs charge every occurrence. Steps count a checked
open conversion once. A dash means no explicit step count.

| Goal | Named applications | Expanded applications | Steps | Bits | Simplified bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Boolean extensionality | 16 | 54 | 11 | 130.94 | 122.47 |
| Diagonal cancellation | 10 | 55 | 2 | 52.74 | 18.69 |
| Projection idempotence | 12 | 57 | 14 | 106.72 | 103.11 |
| List map composition | 38 | 111 | 103 | 306.65 | 306.65 |
| Addition commutativity | 22 | 94 | 301 | 231.31 | 231.31 |
| Irrationality of the square root of two | 49 | 120 | — | 461.66 | 460.60 |

The addition step count uses its local trace proof. The membership proofs
use first-order completeness. These measurements give no bound on
saturation time. The packed shared premise uses 1,721 distinct applications
and the eight-level version uses 1,889. The [arithmetic measurements](lean-projection-arithmetic.md)
include the unwrapped formula and the [program costs](lean-projection-handoff.md)
compare the earlier arithmetic programs.

Run the following from the repository root. Set `weights` to the base
grammar file. For simplified costs, pass a second term table with the
same labels after simplification.

```sh
lake build Hstar.HOL.Calculus Hstar.HOL.Retraction Hstar.Projection.Streams Hstar.Projection.Casts
lake env leanchecker --verbose Hstar.HOL Hstar.Projection
lake test
lake env lean --run scripts/projection_rules.lean --hol
lake env lean --run scripts/projection_rules.lean --definitions
lake env lean --run scripts/projection_rules.lean --hol --delta
lake env lean --run scripts/projection_rules.lean --hol --delta --local
lake env lean --run scripts/projection_sizes.lean
lake env lean --run scripts/projection_sizes.lean --terms > terms.tsv
python3 scripts/projection_costs.py "$weights" terms.tsv --breakdown bool-ext cancel range sqrt2
```
