# The verified accepted-pair enumerator

This guide records the certificate-based implementation present at
`a96feb6`. Use that revision for its file paths and reproduction commands.
The current witness is described in the [A review guide](a-review.md).

The finite SKJ implementation is complete. `A/Definable.lean` assembles its
explicit witness and proves equality with A at commit `f88067c`.
See [the A review guide](a-review.md) for the mathematical argument and checks.

## Sound, covering finite inputs

`CheckedPair.lean` consumes finite certificates instead of running adaptive
rank synthesis inside the calculus. Each input encodes:

1. Closed cut programs r,s and a finite projection chain.
2. A normalization certificate for the interposed program `r (chain (s x))`
   in the one-variable context.

`TreeCode`, `TreeDecorationCode`, and `TreeNormalizationCode` decode and
validate finite syntax and indexed proof data, with encoding/decoding round
trips. The host checker computes the normal result, masks the free x and
output, and runs finite identity comparison. Acceptance returns the masked
pair; rejection returns BOT.

Soundness follows from `CutNormalization.normalize` and identity comparison.
Coverage follows because adaptive synthesis supplies one accepted finite
certificate for each term in `A_eq_sSup_adaptivePairs`.
`A_eq_sSup_checkedTrees` identifies the output supremum with A. Rank
metadata is needed for coverage, but is not a runtime admission premise.

## Actual finite tree programs

`TreeProgram.lean` defines variables, leaf/node construction, case analysis,
recursive calls, and calls to separately compiled finite helpers.
`TreeExpr.realizes` proves that every finite evaluation derivation is
realized by its explicit finite SKJ compilation. The concrete checker has
such derivations on **every raw input tree**; no representability assumption
for arbitrary Lean functions is used.

| Task | Implementation and execution contract |
| --- | --- |
| Projection parsing | `ProjectionTreeProgram`: exact optional `getProjection` on every input |
| Scoped program parsing | `ProgramTreeProgram`: exact optional `getProgram`, rejecting invalid indices |
| Projection and program lists | `TreeListProgram`, `SyntaxListTreeProgram`: parameterized element parser |
| Decoration validation | `DecorationTreeProgram`, `DecorationListTreeProgram`: exact indexed source/target checks |
| Certificate source operations | `ShiftTreeProgram`, `ReplaceTreeProgram`, `ProjectionCompositionTreeProgram`, `CertificateTreeOperations`: substitution, projection chains, zero and length tests |
| All 13 normalization rules | `NormalizationTreeProgram`: exact optional certificate on every raw proof input and valid source/argument indices |
| Complete pair input | `CheckedPairTreeProgram::checkedPairParser_executes`: exact optional checked pair, including all malformed shapes |
| Whole admission algorithm | `CheckedDescriptorTreeProgram::checkedDescriptorProgram_executes`: exact `TreeCode.checkedDescriptor` on every raw input |

Certificate validation uses strong induction on proof size, so indexed source
syntax can grow under substitution. `CheckedPairTreeProgram` also proves
that closed programs' code can be reused when moving to the one-variable
interposed context: their numerical de Bruijn indices do not change.

The compiler uses verified free-variable-aware K/B/C/S abstraction. B and
C remain derived SKJ terms. Correctness holds in every combinatory algebra.
For example, abstracting ten unused binders over a constant takes 21 open
expression nodes, compared with 59,049 under plain S/K abstraction.

## Executable certificates and normalization

The external proof format is unchanged. Validated certificates return richer
canonical execution data:

- `ExecutableDecorationCode` retains variable indices and projection operands.
- `ExecutableNormalizationCode` retains variable indices and arrow codomains.
- A reflexive decoration has exactly its source program's code, so execution
  initializes without a conversion pass.

`DecorationRootTreeProgram` strips inserted masks and composes their
projections. `DecorationRenamingTreeProgram` implements finite represented
index maps under lambda/kappa. `DecorationCompositionTreeProgram` composes
decorations and lists. `DecorationSubstitutionTreeProgram` realizes exact
capture-avoiding substitution, including `CutDecoration.substZero`. Its
lazy data store a replacement and binder lifts; lookup performs renaming.
`DecorationListOperationsTreeProgram` realizes application, projection
chains, length, and prefix removal on decoration data.

`BohmTreeCode`, `BohmWeightTreeProgram`, `IndexRenamingCode`, and
`BohmRenamingTreeProgram` supply normal-tree codes, Scott weights, and
renaming. `BohmVariableApplicationProgram` performs exact variable-only beta
steps. `ProjectionNormalizerTreeProgram` realizes cut, neutral spine,
variable masking, and argument masking.

`IgnoredNormalTreePrograms` computes projection top flags, residual
codomains, Scott subtraction, and ignored-prefix normal trees.
`NormalizationWork` factors projected beta/drop/arrow steps into finite
work items whose leaves resume a smaller certificate.
`NormalizationExecutionTreeProgram` closes the mutual execution induction
for single/list certificates, including all 13 rules and arbitrary further
projection refinements. `normalizationProgram_executes` produces exactly
the host normal tree from the executable certificate and source code.

`EtaCompareTreeProgram` realizes eta and identity comparison at every fuel.
It rejects unequal argument lengths and implements the exact host binder
operations. Weight computation supplies the fuel required for the proved
identity-comparison equivalence. `pairAdmissionProgram_executes` combines
normalization, projection masking, weight, and comparison into exactly the
host Boolean `CheckedPair.admissible`.

## Direct interpretation and final assembly

`QuotedProjectionEvaluation` and `QuotedProgramEvaluation` supply finite SKJ
interpreters for projection and de Bruijn/kappa syntax. Lambda extends a
semantic environment indexed by Scott numerals; kappa retains it.
Correctness holds under every represented environment. The runtime does
not perform bracket abstraction on quoted source programs.

`QuotedPairDescriptor` interprets a compact triple r,s,mask, with leaf
interpreted as BOT. `quotedPairDescriptor_checked` equates its interpretation
with the host checker's returned term. The compiled checker returns this
compact data, avoiding expansion of a compiled masked-pair syntax tree.

`QuotedTreeEnumeration` supplies the finite term `Term.quotedTrees`.
`embed_quotedTrees_callback` proves that applying it to a definable callback
has exactly the completed supremum of that callback's outputs on all finite
tree quotes. Joins remain outside quotations, retaining the identity of
all fields when a callback duplicates its argument.

`TreeFunction.checkedDescriptor` supplies the actual checker program and
its total execution proof. `QuotedPairDescriptor::quotedCheckedDescriptor_eq_A`
then identifies the finite enumeration/interpreter assembly with A.
`A/Definable.lean::aConstructor_eq_A` instantiates this result with that
concrete checker, and `a_definable` supplies the explicit finite witness.
