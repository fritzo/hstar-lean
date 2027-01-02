# Higher-order logic in callable sets

Higher-order logic (HOL) and Zermelo–Fraenkel set theory with choice
(ZFC) transfer to a finite five-tag Horn presentation. The only model
assumption is validity of an explicit closed existential sentence.
Its definition uses 211 distinct binary applications, zero nested
universes and no constant naming a witness. The proof translates
signed deductions from the 33-clause reference theory.

Six short computational answers also have local proofs. For the seventh,
irrationality of the square root of two, the proof of the short equation
uses the stronger internal numeral link. All seven source sequents have
logical transfer in the smaller theory.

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
   the pure callable premise `FirstOrder.Applying.premise`. The translated assertion requires a callable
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
`descent_from` are in `Projection.Representation`. All seven short
conclusions hold in the linked bundle. `Presentation.localAnswers`
proves validity and the guarded equation in the smaller theory for the
other six, including addition and list composition. `withLinks` embeds
a deduction from the pure premise into the linked theory.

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

The Boolean, function and type definition examples already have proofs
using the inherited laws. The following inventory distinguishes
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

## An explicit model and a signed simulation

[Presentation](../Hstar/HOL/Presentation.lean) derives the old premise
inside the new theory. This is the step that lets the smaller encoding
carry proof transfer. Semantic agreement alone would leave this open.

* The three original formula constructors are equality, conjunction
  and denial of an existential. The other two tags are
  `COMP INR f` for the zero test `f x = BOT` at environment `x` and
  `COMP INL p` for negation of `p`. Here `INR` and `INL` are the
  right and left injections. `ZIMP` and `ZALL` abbreviate implication
  and universal quantification. `ZIFF` conjoins the two implications.
  `ZGUARD` builds a universal implication guarded by a membership
  equation, with its precise arguments given by `zguard_apply`.
* `Code.exact` checks expansion of the actual compact sentence into
  `model`. It specializes to the seven callable set laws under one
  existential binder. `model_conversion` proves sequents in both
  directions between this sentence and the three-tag premise. The two
  programs need only be logically equivalent. `Step.sound` interprets
  these sequents on arbitrary completed environments. `Step.replay`
  derives them by the existing formation and entailment rules.
* `recover` uses validity of the new sentence and the forward sequent.
  `Presentation.simulation` proves
  `Proves HOL.bundle a → Proves ConcreteHOL a` for **every** signed
  claim `a`, including reverse inferences. The translation on old
  conclusions is the identity. `Presentation.hol` and
  `Presentation.zfc` give direct corollaries for source derivations.
  `inheritProof` takes the reference deduction into the eight-universe
  theory by forgetting the stronger witness requirements.

`ConcreteHOL` formalizes the sufficient subtheory of the printed rules
and their inherited basis. Definitions are expanded and a binary sequent
is represented by a proof of a pointwise pair. `Cover.exact` justifies
the change of proof rules. The theorem is about finite Horn derivations.
Parsing, scheduling and finite search are separate tests. In particular
the signed proof does not require storing a dense negative sequent relation.

## Local consequences

All the following rows hold independently of the model sentence.
The new definition supplies logical strength. The local rules can act
on terms already present without expanding the existential.

* **Retractions.** Set `p = s ∘ r`. From `r ∘ s ≤ I`, `retract_le`
  gives `p ∘ p ≤ p`. With equality, `range_project` gives idempotence.
  If `a` is a closure and the fixed points of `a` satisfy `f x = x`,
  `fixed_cast` exports `f ∘ a = a`. The inclusion is a single sequent
  between equality formulas.
* **Booleans.** `table_pair` computes the two entries for any function.
  `four_seq` adds agreement at the two extremes to table equality
  before exporting equality after the Boolean input cast. The expansion
  of this cast is checked by `four_eq`. The two-selector counterexample
  above explains the extra hypotheses.
* **Traces.** `zero_sequent` propagates any zero test preserved by each
  transition to equality of its recorded trace with the bottom trace.
  `state_free` relates two transitions `d` and `e` with the state map
  supplied by the environment. The 31-token conclusion has a formation
  guard. Specializing the sequent to a constant state map removes
  `PAIR d e` and the old closed transport certificate.
* **Numerals.** `numeric_iff` characterizes a Scott numeral by agreement
  of every two observers whose numeric traces agree. `numeric_zero`,
  `numeric_succ`, `numeric_add` and `numeric_mul` give the zero case
  and closure under successor, addition and multiplication.
  `smaller_iff` uses the decomposition `n = i + j + 1` for natural
  numbers `i,j`. The closed sequent `strong` gives strong induction
  for any zero test on numerals. These five standalone facts require
  no internal natural numbers in the model sentence. They do not yet
  give a local replay of the arithmetic descent.

**Proof lengths.** The old transport adds 31 steps per occurrence
(`Trace.packed_steps`). The new one costs 16 (`Trace.free` and
`Trace.Cost.replay`). The table counts the substitution at each use
of transport in the existing proofs. Each combinatory conversion counts
as one inference. These counts measure proof structure, with no estimate
of the number of saturation rounds.

| Replay | Previous steps | New steps | Transport uses | Distinct transition pairs removed |
| --- | ---: | ---: | ---: | ---: |
| List map composition | 103 | 73 | 2 | 1 |
| Addition commutes | 301 | 241 | 4 | 2 |

The transition pairs and projections accounted for four and eleven
distinct applications respectively. The new proof introduces sequent
terms of its own. For the diagonal projection, `Trace.range` needs one
step after cancellation, so the two-step cancellation gives idempotence
in three steps instead of fourteen.

## Definition and verification inventory

[CompletedHOL](../Hstar/Pomagma/CompletedHOL.lean) interprets the four
constants and proves the rows over arbitrary elements of the observational
completion. Each definition is a finite SKJ program over inherited names
and earlier definitions. Sizes count distinct binary applications and
prefix tokens of the right-hand side.

| Constant | Applications | Tokens | Checked equation |
| --- | ---: | ---: | --- |
| `MACHINE` | 8 | 17 | `machine_def` |
| `ZIFF` | 5 | 11 | `ziff_def` |
| `ZGUARD` | 9 | 19 | `zguard_def` |
| `HOLMODEL` | 211 | 1,121 | `holmodel_def`, `sentence_def` |

`NLESS x y` excludes `x ≤ y`. `DETERMINISTIC f` says a program
without join or `TOP` bounds `f` from above. `STRICT f` means
`f BOT = BOT` and `NSTRICT` is its negation. All four constants are
deterministic and non-strict. The model ignores its environment
(`model_constant`), so each one-argument instance is deterministic
and strict. `MACHINE`, `ZIFF` and `ZGUARD` are non-strict through
two arguments. Their checked strict boundaries occur at three, three
and twelve arguments respectively. The printer includes separation at
both extremes and restricts variable counts to two. Longer boundary
lemmas stay in Lean. Determinism propagates under application to
deterministic arguments. `transition_counterexample` and
`recorder_counterexample` show why it needs a hypothesis.

The [printer](../scripts/projection_rules.lean) supplies four equations,
30 logical and order rows, and 32 supplementary facts. There are no
new binary operations or relations. After introducing the variables
use `verifyHOLFact` on unconditional goals and `verifyHOLImpl` after
introducing the hypotheses of conditional goals. These tactics keep
the model folded. The prefix notation uses `APP f x = f x`,
`COMP f g x = f (g x)`, `TRAN f g x = f x g` and
`SUBS f g x = f x (g x)`.

```sh
lake test
lake env leanchecker Hstar.HOL.Coherence Hstar.HOL.Presentation Hstar.HOL.Transfer \
  Hstar.HOL.Representation Hstar.Pomagma.CompletedHOL \
  Hstar.Pomagma.CompletedWorkZ2Bounds Hstar.Pomagma.CompletedWorkZ2Ext
lake env lean --run scripts/projection_rules.lean --hol --definitions > definitions.theory
lake env lean --run scripts/projection_rules.lean --hol --delta > hol-delta.theory
lake env lean --run scripts/projection_rules.lean --hol --unary > hol-unary.theory
lake env lean --run scripts/projection_sizes.lean --panel > panel.tsv
lake env lean --run scripts/projection_sizes.lean
```

All 66 generated obligations passed at 20,000 heartbeats each. The
same limit held for 1,322 checks across the larger theory collection
including compiler assumptions. The combined theory loaded all four
definitions. Compiled instructions
grew from 52,491 to 54,948 and their encoding from 198,569 to 207,904
bytes (4.70%). The initial number of pinned classes rose from 3,864
to **4,168**. The full version exceeds a 4,096-class budget.
Appending `--small` to the delta command omits the closed four-point
sequent and the five numeral facts. It preserves the simulation and
initializes at **4,084** classes, leaving little search space.
The two versions have identical instruction sizes.

## Finite simplification experiment

Four of seventeen terms became cheaper under the same probabilistic
context-free grammar. The arithmetic and list programs did not improve
in this experiment. The table reports bits, the sum of negative
base-two logarithms of production probabilities.

The three spellings in the tab-separated panel use the base vocabulary
with retractions, the five-tag vocabulary and the HOL vocabulary.
All 51 spellings were checked. In both runs, after initialization we
supplied only the lower bounds `BOT ≤ t` for the same seventeen HOL
terms `t`, saturated to a fixed point at capacity 8,192 and simplified.
No target equalities were supplied. The previous and current runs ended
at 3,943 and 4,230 classes. This measures seeded simplification. It
does not measure unseeded discovery.

Two control runs isolated the role of `table_pair`. Removing just this
equation from the new presentation restored the previous fixed costs
for all seventeen terms. Adding just this equation to the previous
presentation reproduced every new fixed cost. Thus the four gains on
this panel need neither the model definition nor the induction rules.
Some equal-cost list expressions differed between runs.

The fixed columns use the earlier HOL weights. The last column adds
weight 0.0019 each for `ZIFF` and `ZGUARD` before normalization.

| Program or goal | Previous fixed | Current fixed | Current normalized |
| --- | ---: | ---: | ---: |
| table | 31.12 | 31.12 | 31.15 |
| diag | 12.53 | 12.53 | 12.55 |
| fst | 9.05 | 9.05 | 9.06 |
| pick | 9.05 | 9.05 | 9.06 |
| functional | 50.27 | 17.16 | 17.18 |
| add | 40.49 | 40.49 | 40.55 |
| mul | 76.81 | 76.81 | 76.92 |
| sameNat | 64.03 | 64.03 | 64.12 |
| mapList | 68.83 | 68.83 | 68.93 |
| botMap | 51.11 | 51.11 | 51.17 |
| bool-ext | 97.91 | 27.62 | 27.65 |
| cancel | 18.92 | 18.92 | 18.94 |
| choice | 92.85 | 27.62 | 27.65 |
| higher | 109.07 | 35.73 | 35.77 |
| lists | 304.59 | 304.59 | 305.01 |
| sums | 227.79 | 227.79 | 228.11 |
| sqrt2 | 460.64 | 460.64 | 461.29 |
| **Total before rounding** | **1,725.05** | **1,483.09** | **1,485.08** |

For example, the last simplification of the higher-order goal has the
form `W ZEQ (CI ZRIGHT)`, where `CI x f = f x` and `ZRIGHT` projects
the second field of the first component. The two compared functions
have merged. A short representation by itself gives no derivation of
a validity claim.

To rescore the two simplified term lists, supply the earlier grammar
as `weights.json`.

```sh
python3 scripts/projection_costs.py --mode expanded weights.json prior.tsv current.tsv
python3 scripts/projection_costs.py --mode hol weights.json current.tsv
```
