# Basic type rule review

Every rule in the reviewed revision of Pomagma's `types.theory` has a checked
counterpart in the concrete H* observation semantics. All casts have explicit
finite SKJ definitions. This validates these particular types; it does not
prove the general conjectured definable types theorem or a generic dispatch
rule for arbitrary callbacks `A f`.

The source specification uses the corrected `closures.theory`. Sibling
repositories are references, not build dependencies. Import
`Hstar.BasicTypes` for the interface, and `Hstar.TypeExamples` for checked
counterexamples to assuming narrowed casts preserve joins.

The reviewed specification is `../pomagma-private/pomagma/theory/types.theory`,
at sibling commit `13ea6698` ("Add BOOX and BOX closures to types.theory"),
SHA-256 `d638e801c98fdcf948f5e54288047620d77f2ecdb3c5f45d1ff39f8451735fa7`.
This pins the claim to the reviewed rules even if the sibling file changes.

## Rule correspondence

Unless qualified, theorem names below are in `Hstar.Observation.Behavior`.
`falseSelector = K I` denotes F; `intersection` denotes P; `closure` denotes V.
Inference-rule comparisons are proved as equivalences. Curried constructor-handler
comparisons are expressed pointwise in their payloads by extensionality.
`Term.box = C I` denotes CI, the one-field tuple constructor.

| Source block | Finite definition / exact source bridge | Rules and main theorem names |
| --- | --- | --- |
| TOP, I, V | `Term.closure` | `closure_top`, `closure_identity`, `closure_universe` |
| DIV | `Term.div`; `aConstructor_k` identifies its A expression | `closure_div`, `div_bot`, `div_range_rule`, `div_comp_le_iff` |
| UNIT | `Term.unitCast = SEMI ⊔ J I` | `closure_unitCast`, `unitCast_identity`, `join_identity_le_unitCast`, `unitCast_range`, `unitCast_comp_le_iff` |
| SEMI | `Term.rawSemi`; `rawSemi_eq_semiCandidate` identifies the independent implementation | `semiCandidate_preservesJoin`, `closure_semiCandidate`, `semiCandidate_bot`, `semiCandidate_identity`, `semiCandidate_range_rule`, `semiCandidate_comp_le_iff` |
| BOOOL | `Term.rawBoool` | `rawBoool_preservesJoin`, `closure_rawBoool`, `rawBoool_bot`, `rawBoool_k`, `rawBoool_false`, `rawBoool_join`, `rawBoool_range_rule`, `rawBoool_comp_le_iff` |
| BOOL | `Term.boolCast`, `boolDisambiguator_apply` | `closure_boolCast`, `boolCast_bot`, `boolCast_k`, `boolCast_false`, `boolCast_range`, `boolCast_comp_le_iff` |
| BOOX | `Term.rawBoox`, `rawBoox_eq_polynomial`, `booxTransport_apply` | `rawBoox_preservesJoin`, `closure_rawBoox`, `rawBoox_bot`, `rawBoox_top`, `rawBoox_box`, `boox_valid_iff`, `rawBoox_reject`, `rawBoox_valid_or_top` |
| BOX | `Term.boxCast`, `boxCast_eq_intersection`, `boxDisambiguator_apply` | `closure_boxCast`, `boxCast_top`, `boxCast_box`, `boxCast_bot`, `boxCast_box_join`, `boxCast_range`, `boxCast_comp_le_iff` |
| MAAYBE | `Term.rawMaaybe`, `maaybeTransport_apply` | `rawMaaybe_preservesJoin`, `closure_rawMaaybe`, `MaaybeNatural.none.fixed`, `MaaybeNatural.some.fixed` |
| MAYBE | `Term.maybeCast`, `maybeDisambiguator_apply`, `maybeHandler_apply`, `someMerge_apply` | `closure_maybeCast`, `maybeCast_bot`, `maybeCast_k`, `maybeCast_inr`, `maybeCast_mixed`, `maybeCast_inr_join`, `maybeCast_range`, `maybeCast_comp_le_iff` |
| SUUM | `Term.rawSuum`, `suumTransport_apply` | `rawSuum_preservesJoin`, `closure_rawSuum`, `SuumNatural.inl.fixed`, `SuumNatural.inr.fixed`, `SuumNatural.bot.fixed` |
| SUM | `Term.sumCast`, `sumDisambiguator_apply`, `sumLeftHandler_apply`, `sumRightHandler_apply`, `mergePayload_apply` | `closure_sumCast`, `sumCast_bot`, `sumCast_inl`, `sumCast_inr`, `sumCast_inl_join`, `sumCast_inr_join`, `sumCast_mixed`, `sumCast_range`, `sumCast_comp_le_iff` |
| PROOD | `Term.rawProod`, `proodTransport_apply` | `rawProod_preservesJoin`, `closure_rawProod`, `ProodNatural.pair.fixed`, `ProodNatural.bot.fixed` |
| PROD | `Term.prodCast`, `prodDisambiguator_apply` | `closure_prodCast`, `prodCast_pair`, `prodCast_bot`, `prodCast_range`, `prodCast_comp_le_iff`; additional `prodCast_pair_join` |
| NUUM | `Term.nuumCast`, `nuumCast_eq_fixed`, `nuumCast_unfold` | `nuumCast_preservesJoin`, `closure_nuumCast`, `nuumCast_bot`, `nuumCast_k`, `nuumCast_inr`, `nuumCast_infinity` |
| NUM | `Term.numCast`, `numCast_eq_fixed_body`, `numBody_apply`, `numBranch_apply` | `closure_numCast`, `numCast_bot`, `numCast_k`, `numCast_succ`, `numCast_infinity`, `numCast_range`, `numCast_comp_le_iff` |
| SUCC | `Term.numSucc`, `numSucc_apply`, `numGuard_apply` | `numSucc_top`, `numSucc_bot`; `numCast_succ` covers every listed finite SUCC inhabitant, including nested and partial numerals |
| PRED | `Term.numPred`, `numPred_apply` | `numCast_eq_pred_succ`, `numPred_top`, `numPred_bot`, `numPred_k`, `numPred_succ_bot`, `numPred_succ_k`; additional universal `numPred_succ` |

The `.fixed` entries refer to the named constructor naturality proof followed
by its fixed-point theorem, e.g. `(MaaybeNatural.some a).fixed`. This notation
is a proof composition, not an additional declaration name.

## Recursion and semantic scope

`leastFixedPoint_eq_pomagma_y` identifies the operational Y with the source
`COMP (W I) (CB (W I))`. FIX is Y applied to an abstraction. For NUM, merely
tying NUM/SUCC's unfolding equations would not establish the original FIX
expression: `numCast_eq_fixed_body` proves leastness with the resulting SUCC
held fixed. It uses only `propext` and `Quot.sound`.

The range statements preserve the input-side `x = BOT` clause where the
source uses it. BOX, MAYBE, SUM, and PROD extract payloads from the cast output.
NUM's TOP case is included as `SUCC (PRED TOP)`. Its proof covers partial and
infinite values and assumes no finite numeral enumeration. NUUM is proved to
satisfy its listed rules; no extra exhaustive NUUM classification is claimed.

A is the explicit finite term equal to the specified completed supremum.
The downstream equalities and comparisons are in the definable observation
quotient. No application on arbitrary completed elements, identification
with a specified Scott/D∞ model, or additional calculus axiom is assumed.

## Reproduction and audit

From the repository root, with its pinned toolchain and Mathlib:

```sh
lake build
lake env leanchecker Hstar.Boox
lake env leanchecker Hstar.Box
lake env leanchecker Hstar.TypeExamples
lake env leanchecker --fresh Hstar.TypeExamples
lake env lean --stdin <<'LEAN'
import Hstar.TypeExamples
#print axioms Hstar.Observation.Behavior.leastFixedPoint_eq_pomagma_y
#print axioms Hstar.Observation.Behavior.intersection_fixed_iff
#print axioms Hstar.Observation.Behavior.comp_le_iff_of_idempotent
#print axioms Hstar.Observation.Behavior.aConstructor_k
#print axioms Hstar.Observation.Behavior.rawSemi_eq_semiCandidate
#print axioms Hstar.Observation.Behavior.unitCast_range
#print axioms Hstar.Observation.Behavior.boolCast_range
#print axioms Hstar.Observation.Behavior.booxTransport_apply
#print axioms Hstar.Observation.Behavior.closure_rawBoox
#print axioms Hstar.Observation.Behavior.rawBoox_preservesJoin
#print axioms Hstar.Observation.Behavior.boox_valid_iff
#print axioms Hstar.Observation.Behavior.rawBoox_reject
#print axioms Hstar.Observation.Behavior.rawBoox_valid_or_top
#print axioms Hstar.Observation.Behavior.boxCast_fixed_iff
#print axioms Hstar.Observation.Behavior.boxCast_range
#print axioms Hstar.Observation.Behavior.boxCast_comp_le_iff
#print axioms Hstar.Observation.Behavior.closure_boxCast
#print axioms Hstar.Observation.Behavior.box_join_ne
#print axioms Hstar.Observation.Behavior.boxCast_not_preservesJoin
#print axioms Hstar.Observation.Behavior.prodCast_range
#print axioms Hstar.Observation.Behavior.maybeCast_range
#print axioms Hstar.Observation.Behavior.sumCast_range
#print axioms Hstar.Polynomial.constructor_join_context_density
#print axioms Hstar.Observation.Behavior.nuumCast_preservesJoin
#print axioms Hstar.Observation.Behavior.nuumCast_infinity
#print axioms Hstar.Observation.Behavior.numCast_eq_fixed_body
#print axioms Hstar.Observation.Behavior.numCast_range
#print axioms Hstar.Observation.Behavior.numCast_eq_pred_succ
#print axioms Hstar.Observation.Behavior.numCast_infinity
#print axioms Hstar.Observation.Behavior.numCast_comp_le_iff
#print axioms Hstar.Observation.Behavior.prodCast_not_preservesJoin
LEAN
```

The BOOX/BOX extension is described in [tuple-types.md](tuple-types.md).
Its full build (928 jobs), ordinary replay of `Hstar.Boox`, `Hstar.Box`,
and `Hstar.TypeExamples`, fresh replay of `Hstar.TypeExamples`, and displayed
axiom audit passed. Fresh replay checks all imported declarations too,
including the BOOX/BOX proofs. The supplied sibling `BooxReview.lean` also
checked unchanged against the rebuilt local imports.

The full build, ordinary replay and fresh replay of `Hstar.TypeExamples`
passed for this milestone. The focused UNIT/BOOL/PROD/MAYBE/SUM/NUUM/NUM
modules also passed fresh replay. The displayed axiom audit passed.

All listed theorem dependencies are contained in the standard
`propext` (propositional extensionality), `Classical.choice` (choice), and
`Quot.sound` (quotient soundness). Kernel replay uses Lean's
kernel, not an implementation-independent verifier. Targeted builds and
ordinary/fresh replay of the focused modules are also available, e.g.
`lake build Hstar.Num` and `lake env leanchecker --fresh Hstar.Num`.
