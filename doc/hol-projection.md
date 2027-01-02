# Higher-order logic in callable sets

Every derivation in the higher-order logic (HOL) calculus transfers
to a Horn deduction of validity in the 33-clause bundle. The proof uses
the shared callable set model without nested universes. The translated
falsehood fails in the observational completion. The computational layer
shares the Lean projection's arithmetic, lists and finite trace rules.
The seven short exports use 10–49 named applications. Two selectors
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

## From a sequent to a closed validity claim

[Transfer](../Hstar/HOL/Transfer.lean) associates a finite program
`target Γ H p` to each sequent, independently of its proof.
`Derives.transfer` takes a derivation of that sequent to
`Proves bundle (truth (target Γ H p))`. Here `Proves` is Horn
derivability and `truth` requests validity. `Derives.inherited`
gives the same deduction in the eight-level bundle.

1. **Bind the parameters.** `Tm.emit` compiles a term into a membership
   expression. `Closing.params` gathers the distinct type variables of
   the context, hypotheses and conclusion. `statement` universally binds
   their carriers, the term variables and one choice graph. The guards
   require nonempty carriers, well-typed arguments and a graph that
   selects from every nonempty subset of each type used for choice.
   The hypotheses and conclusion share these bindings.
2. **Interpret choice.** A valuation `Val` assigns carriers and selects
   graphs by carrier. `Closing.valuation` uses the bound graph wherever
   it covers the carrier and the model selector elsewhere. The latter
   case can occur inside a proof at types absent from its conclusion.
   Type substitution preserves this policy. In particular coincident
   carriers always use the same operator. `Derives.closed` discharges
   the slot conditions of `Derives.formula` at every guarded assignment.
3. **Check the guards.** `Sets.common` bounds the finite family of
   carriers by their union and restricts the global selector to its
   power set. This internal graph agrees with the original choice
   operator on each inhabited carrier. Consequently `recover` takes
   truth of the closed sentence back to truth under every original
   valuation satisfying the assumptions. This rules out vacuity even
   for open sequents containing choice.
4. **Derive validity.** `introduce` uses first-order completeness with
   the linked premise. The translated assertion requires a callable
   set witness and the closed sentence in every such witness.
   `Derives.binary` proves semantic entailment from the model in the
   five-tag interpretation. `invalid` and `underivable` check the
   translation of the closed HOL falsehood itself.

`Examples.choice_transfer`, `Examples.fixed_transfer` and
`Examples.infinity_transfer` cover choice at a function type, a
polymorphic type definition under a hypothesis, and infinity.
The theorem gives forward transfer. The converse check concerns
semantic truth only.

## Which source proofs give short equations?

[Coherence](../Hstar/HOL/Coherence.lean) connects three families of
source sequents to computational queries. `Derives.exportShort` takes
a derivation and a `Compiles` witness. It returns the packed logical
deduction, validity of the short formula and native equality of its
guarded sides. The witness fixes the program parameters, the observation
boundary and any additional arithmetic obligation. A general HOL
derivation always has logical transfer. The short compiler covers the
families below.

| Benchmark | HOL source derivation | Logical transfer | Short export |
| --- | --- | --- | --- |
| Boolean extensionality | `Tests.bool_checked` | Closed equality | `Tests.boolean` compares two truth tables |
| Diagonal subtype | `Tests.typedef_checked` and `Tests.cancel_checked` | Closed fixed-set existence and cancellation | `Tests.typedef_range` identifies the fixed set and `Tests.cancellation` exports the concrete retraction |
| Addition commutes | `Numbers.checked commutes` | Induction sequent | `Numbers.addition` uses `sum_from` |
| List map composition | `Fusion.checked` | Polymorphic fold equality | `Fusion.mapMap` for any two programs |
| Hilbert choice | `Tests.choice_checked` | Closed singleton law on Booleans | `Tests.choice` observes both selected values |
| Irrationality of the square root of two | `Numbers.checked rootTwo` | Induction sequent | `Numbers.irrationality` uses `descent_from` |
| Predicates on predicates | `Tests.higher_checked` | Closed extensional equality | `Tests.higherOrder` passes each table to an arbitrary observer |

In the table, applying `Derives.transfer` to the proof in the second
column yields the third. `commutes`, `rootTwo`, `sum_from` and
`descent_from` are in `Projection.Representation`. Every short
conclusion is unconditional in the shared Horn bundle.

**Arithmetic.** The source language has individuals and functions.
The two source proofs are open sequents over comparison, addition,
multiplication, successor and zero. For a polynomial assertion about
two individuals, let `P y` mean that the assertion holds for every first
argument at the second argument `y`. The irrationality assertion is
`x² ≠ 2(y+1)²`, so the denominator is positive. The two hypotheses
are strong induction and progress of `P`. Progress means that if
`P` holds below `y`, it holds at `y`. The HOL proof specializes
induction to this predicate. The arithmetic of descent is proved
separately in the linked set model.

`Numbers.project` combines the **transferred** sequent and the
membership deduction of descent by conjunction. In every model of
that conjunction, `Numbers.induction_holds` supplies the induction
law by foundation. `Numbers.evaluate` interprets the operations
by internal recursion and proves agreement with the numeral decoder.
`Numbers.counter` identifies failure of `P` with a decoded
counterexample. The descent deduction therefore supplies progress.
`Identity.project` exports the resulting universal assertion to the
numerical trace. This route uses no assumption of an externally
well-founded model.

**Lists.** The HOL proof takes a list in its Church representation,
a function taking a fold step and seed to a result. Mapping precomposes
the step on its element argument. Two successive maps and one map of
the composition agree by beta conversion, with arbitrary element
and result types and two endomorphisms of the element type.
`Fusion.separate` tests the transferred equality on a singleton.
For any two words in the endomorphisms, a finite set containing their
suffixes suffices to distinguish the order of composition. The linked
list decoder reads these words as Scott lists of two distinct labels.
Equal words then give an equational replay by trace induction on Scott
lists. `Fusion.reversed` rules out the reversed order.

**Finite observations.** The Boolean programs represent constant
truth, reflexivity, singleton selection, identity and diagonal
cancellation. `Tests.coherent` proves both table entries agree with
the internal function. Selection on a singleton needs only the test
at true, since exactly one of the two Booleans satisfies the predicate.
No unrestricted choice program is supplied. In the higher-order test,
a predicate `P` accepts Boolean functions. The two functionals apply
`P` to singleton selection and identity respectively. `Tests.setExt`
proves equality from agreement at a fresh predicate. `Tests.functional`
proves agreement with internal evaluation for each predicate represented
on tables. The short equality itself holds for every completed observer.
`Tests.negative` separates identity from constant truth by evaluation
at false.

The diagonal source predicate compares the fields of a Boolean-indexed
pair. The scoped type definition gives an endomorphism with this
predicate as its fixed set. `Tests.typedef_range` checks that set
against the concrete projection on the encoded pairs. It makes no claim
about the abstract endomorphism away from the diagonal. The separate
cancellation proof justifies the short equation for the chosen programs.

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

The [printer](../scripts/projection_rules.lean) emits 18 additional
rows with `--hol --delta`. There are two named constants and no new
relations. A nullary is a constant with no arguments. `NLESS x y`
means that `x` is not below `y` in the observational order.

| Rows in the numbered inventory | Meaning | Count |
| --- | --- | ---: |
| 13, 29–31, 42–50 | Application congruence shortcut, three trace laws, eight bounds and order reflection for the trace recorder `MACHINE` | 13 |
| 22, 38–41 | Validity and both extreme exclusions before and after one application of `HOLMODEL` | 5 |

The [trace audit](lean-projection-handoff.md) compares the two
state-change presentations. The standalone Lean inventory uses
`LEVELS` for the eight-level assertion. To extend the HOL inventory,
only its validity and four bounds are additional.

**Model elimination.** The spelling `HOLMODEL` uses only capital letters
so the name parses as a constant. Its checked definition `modelTerm`
packs the unchanged shared premise. The printer omits the expansion.
`named`, `bounds` and `applied` justify its five basic facts.

**Projection audit.** The printer omits former rows 51–52.
`projectionProofs` and `projections` still certify validity of
`COMP ZHD HOLMODEL` and `COMP ZTL HOLMODEL`, the two compositions
with the pair projections. Without the definition, neither term
reveals a particular arithmetic operation or membership clause.
The inherited projection rules that use validity of the first
component also require the pair to encode a proof. Validity of
the model supplies no such premise. Generic validity propagation
can still use either fact, but the two opaque terms have no dedicated
separation bounds. Neither is needed by the short replays. This is
a rule dependency audit, with no measured saturation speedup claimed.

For any formula `q`, `eliminate` equates `Z2SEQ HOLMODEL q` with
`Z2VALID q`. For arbitrary programs `x` and `y`, `exportEq` reduces
entailment of their equality formula to actual equality. Both follow
from the existing entailment and validity rules, so the printer adds
no duplicate one- or two-variable rule.

## Verification and benchmark handoff

[CompletedHOL](../Hstar/Pomagma/CompletedHOL.lean) proves every printed
row over arbitrary completed elements. Import `Hstar.Pomagma.CompletedHOL`
and interpret the names `MACHINE` and `HOLMODEL` by the constants of the
same name in that namespace. The module also exports `LEVELS` and
`levels_valid` for the separate eight-universe extension.

After introducing the program variables, `verifyHOLFact` closes the
unconditional goals. For a conditional row, introduce the premise and
use `verifyHOLImpl`. Both match with reducible transparency so lookup
leaves the large model folded. The spellings use `APP f x = f x`,
`COMP f g x = f (g x)`, `TRAN f g x = f x g` and `SUBS f g x = f x (g x)`.
The verification run checked 45 generated obligations under a limit of
20,000 heartbeats per rule, counting common rows in both variants.
It included the one definition and the eight optional unary facts.

| Output | Use |
| --- | --- |
| `hol-closed.theory` | 18 rows with `state_closed`, a sequent using three environment projections |
| `hol-local.theory` | 18 rows with `state_local`, a two-variable conditional equation |
| `hol-definitions.theory` | `machine_def` in the shared vocabulary |
| `hol-unary.theory` | Eight optional facts on the two constants and their applications |
| `panel.tsv` | Tab-separated prefix terms for ten programs and seven projected goals |

Choose one 18-row file and include the definition in both experiments.
The other 17 rows coincide, including `state_self` and `output`.
Keep the unary supplement the same on both sides for a comparison
of the state rules. No separate observer constant is required.

**Unary facts.** `DETERMINISTIC f` means that a program without join or
`TOP` bounds `f` from above. `STRICT f` means `f BOT = BOT`, and
`NSTRICT f` is its negation. The table gives the exact strictness
boundary. The determinism column gives sufficient hypotheses.

| Program | Determinism | Strictness |
| --- | --- | --- |
| `MACHINE` | Unconditional | Non-strict |
| `MACHINE d`, `MACHINE d f` | All supplied arguments deterministic | Non-strict |
| `MACHINE d f x` | All supplied arguments deterministic | Strict |
| `HOLMODEL` | Unconditional | Non-strict |
| `HOLMODEL x` | Unconditional by `model_constant` | Strict |

The base application rule already propagates determinism.
`transition_counterexample` and `recorder_counterexample` refute
unconditional propagation with `TOP` in the respective slots.
`trace_strict` follows from the pair selector law and stays out of
the supplement because it has three variables. A closed formula
ignores its environment even beneath quantifiers. This gives
`model_det` for arbitrary inputs, and the outer conjunction gives
`model_strict`.

**Panel.** The columns `skja`, `z2` and `hol` use the base combinators
with retractions, the second-order formula vocabulary and the HOL
extension respectively. The latter two abbreviate projections,
pointwise pairing and equality. Only the last column names the
recorder. `diag` and `fst` are the diagonal representation and its
left inverse. `pick` is singleton selection, and `functional` passes
its table to an observer. The list and stream programs `mapList`
and `botMap` map the left injection. The composition goal uses the
left and right injections in sequence. The seven formula rows are
`bool-ext`, `cancel`, `choice`, `higher`, `lists`, `sums` and `sqrt2`.
All 51 terms were checked against their original completed denotations.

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
These are target proofs independent of `Derives.transfer`.

## Measurements and checks

The seven short goals use at most 49 distinct named applications. Costs in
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
| Singleton choice | 15 | 54 | 11 | 128.33 | 124.25 |
| Predicates on predicates | 17 | 56 | 13 | 144.63 | 140.55 |
| List map composition | 38 | 111 | 103 | 306.65 | 306.65 |
| Addition commutativity | 22 | 94 | 301 | 231.31 | 231.31 |
| Irrationality of the square root of two | 49 | 120 | — | 461.66 | 460.60 |

Step counts use the direct local proofs, including the separate trace
proof for addition. The membership proofs
use first-order completeness. These measurements give no bound on
saturation time. With the recorder named, the shared formula
(`shared-term`) has 1,714 distinct applications and its query from
truth (`shared`) has 1,721. The corresponding eight-level counts
are 1,882 and 1,889. The [arithmetic measurements](lean-projection-arithmetic.md)
and [program costs](lean-projection-handoff.md) compare the earlier programs.

Run the following from the repository root. Set `weights` to the base
grammar file. For simplified costs, pass a second term table with the
same labels after simplification.

```sh
lake build Hstar.Pomagma.CompletedHOL Hstar.HOL.Coherence Hstar.Projection.Streams Hstar.Projection.Casts
lake env leanchecker --verbose Hstar.Pomagma.CompletedHOL Hstar.HOL Hstar.Projection
lake test
lake env lean --run scripts/projection_rules.lean --hol
lake env lean --run scripts/projection_rules.lean --definitions > hol-definitions.theory
lake env lean --run scripts/projection_rules.lean --hol --delta > hol-closed.theory
lake env lean --run scripts/projection_rules.lean --hol --delta --local > hol-local.theory
lake env lean --run scripts/projection_rules.lean --hol --unary > hol-unary.theory
lake env lean --run scripts/projection_sizes.lean --panel > panel.tsv
lake env lean --run scripts/projection_sizes.lean
lake env lean --run scripts/projection_sizes.lean --terms > terms.tsv
python3 scripts/projection_costs.py "$weights" terms.tsv --breakdown bool-ext cancel choice higher lists sums sqrt2
```
