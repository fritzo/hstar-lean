# Implementing the accepted-pair enumeration

A is still open. Commit `04c5f86` proves exact density of finite SKJ pairs
selected by a total Boolean test. The remaining work is to implement a
sound, covering quoted checker in finite SKJ.

## Checked enumeration layer

`QuotedTree.lean` gives Scott encodings of finite binary trees.
`QuotedTreeEnumeration.lean` defines one finite term `Term.quotedTrees`.
For every definable callback f, its application to this term is exactly
the completed supremum of `f (quote t)` over all finite binary trees t:

```text
Completion.embed_quotedTrees_callback
```

The proof computes finite fixed-point stages as finite lists. A callback
receives one complete quote. Joins are outside the quotes, retaining the
identity of all fields of a candidate even when the callback duplicates it.
This supplies the enumeration layer; the family-specific admission
implementation remains incomplete.

## Checker and compiler interface

`TreeProgram.lean` now supplies the small first-order tree language:
variables, leaf/node construction, case analysis, recursive calls, and
calls to separately compiled finite helpers. `TreeExpr.realizes` proves
that every finite evaluation derivation is realized by the compiled SKJ
program. An actual checker and its finite executions still need to be
constructed; arbitrary Lean definitions are not assumed to have realizers.

`QuotedTermEvaluation.lean` also supplies a finite SKJ syntax interpreter,
with `quotedEval_correct` for every finite source term. Thus a tree program
returning a checked syntax tree can be composed with that interpreter to
produce the required pair behavior.

The host checker in `CheckedPair.lean` consumes quoted *certificates*
rather than execute the entire adaptive rank synthesis. Its input contains:

1. Closed cut programs r,s and a finite projection chain.
2. A finite normalization certificate for the interposed program
   `r (chain (s x))`, in the one-variable context.

`TreeCode`, `TreeDecorationCode`, and `TreeNormalizationCode` decode and
validate the finite syntax, certificate indices, and syntactic zero tests.
Every existing certificate has a proved encoding/decoding round trip.
`TreeCode.checkedTerm` computes the normal result, masks the free x and
output, and runs identity comparison. On acceptance it returns the finite
SKJ code of the masked pair; otherwise it returns BOT.
`A_eq_sSup_checkedTrees` proves that the outputs have supremum exactly A.
`QuotedTermEvaluation` can interpret the returned syntax tree. The current
implementation target instead returns a compact descriptor, as described below.

Soundness follows from `CutNormalization.normalize` and identity comparison.
Coverage follows because the adaptive construction supplies one accepted
finite certificate for each term in `A_eq_sSup_adaptivePairs`. Rank metadata
is needed for that coverage proof, but need not be checked at runtime:
admission of each actual masked pair is checked directly.

The remaining obligation is a concrete `TreeExpr` program realizing
`TreeCode.checkedDescriptor` on every finite tree, with finite execution proofs.
The host checker's soundness and coverage are proved; arbitrary Lean
functions are not assumed to have SKJ realizers. Constructing and verifying
that concrete program is required before claiming `ADefinable`.

## Concrete program implementation

`Hstar.projectionTreeFunction` is
an actual finite recursive program with executions on **every** input. It
returns the canonical optional result of `TreeCode.getProjection` exactly.
Its supporting scope-safe builders, structural equality, finite constructor
dispatch, and option sequencing also have checked execution proofs.

This establishes the first recursive parser through the complete compiler
path. `ProgramTreeProgram` now also realizes scoped cut-program parsing exactly
for every canonical scope and arbitrary input. The scope check rejects
malformed and out-of-range de Bruijn indices. `SyntaxListTreeProgram`
instantiates a proved parameterized list parser for projections and scoped
programs, supplying the chain and argument-list decoders.
`DecorationTreeProgram` and `DecorationListTreeProgram` now realize both
decoration validators exactly, checking source/target indices and retaining
canonical certificate data. `ShiftTreeProgram` and `ReplaceTreeProgram`
compute capture-avoiding shifts and replacement on valid scoped programs,
with exact agreement with `CutProgram.substZero` for beta steps.
`ProjectionCompositionTreeProgram` and `CertificateTreeOperations` supply
projection folding, cut/application source construction, ignored-argument
masks, list length checks, and the exact syntactic zero predicate.
`NormalizationTreeProgram` now realizes all 13 normalization rules and the
mutual certificate-list mode exactly, for every finite proof input and valid
source/argument indices. A strong induction on certificate size allows the
indexed source to grow under substitution. This includes rejection of invalid
projection chains, decorations, zero tests, and length or prefix metadata.
Normalization and identity comparison still need verified realizers
before the complete checker can be compiled.

The tree-program compiler now uses verified free-variable-aware K/B/C/S
abstraction. B and C remain derived SKJ terms. The correctness theorem holds
in every combinatory algebra; no observational or extensional hypothesis is
required. As a simple size check, abstracting ten unused binders over one
constant takes 21 open-expression nodes rather than 59,049 with plain S/K
abstraction. This avoids the observed expansion in larger interpreter clauses.

## Direct interpretation and final assembly

`QuotedProjectionEvaluation` and `QuotedProgramEvaluation` supply finite SKJ
interpreters for the quoted projection and de Bruijn/kappa syntax. Lambda
extends a semantic environment indexed by Scott numerals; kappa retains it.
Correctness holds for all scoped programs under every represented environment.
No bracket abstraction executes on the quoted program.

`QuotedPairDescriptor` interprets a descriptor containing r,s and their mask,
with leaf denoting BOT. `TreeCode.checkedDescriptor` returns this compact
triple exactly when the existing host checker accepts. The proved
`quotedPairDescriptor_checked` identifies its interpretation with
`TreeCode.checkedTerm`, so its outputs still have supremum exactly A.

`ADefinable_of_checkedDescriptor_program` proves the final assembly theorem:
an actual `TreeFunction TreeCode.checkedDescriptor` produces a finite A
witness by composing its program with the descriptor interpreter and applying
the quoted-tree enumerator. This is an open implementation obligation, not an
assumption of host-function computability. Runtime output generation now only
requires assembling three already checked syntax fields.

The normal-output layer now has `BohmTreeCode`, exact Scott weight
computation, and executable index maps. `BohmRenamingTreeProgram` is uniform
in both scopes and the represented renaming; lifting is a small map
constructor, without an ambient-context-sized array.
`BohmVariableApplicationProgram` uses it to perform exact variable-only beta
steps on finite normal trees. `ProjectionNormalizerTreeProgram` now realizes all four projection operations
exactly: cut, neutral spine, variable masking, and argument masking. Its
induction constructs cut before spine, then derives masking by tree recursion.
Certificate execution and identity comparison remain to be compiled.

## Executable certificate output

Validation retains all constructor operands required by execution.
`ExecutableDecorationCode` stores variable indices and projection operands;
`ExecutableNormalizationCode` stores variable indices and arrow codomains.
The external proof format and its typed decoders remain unchanged. Both
compiled validators now return these richer canonical codes exactly.
A reflexive decoration has exactly its source program's code, with a proved
equality, so initializing certificate execution requires no conversion pass.

`DecorationRootTreeProgram` strips inserted root masks and composes their
projections. `DecorationRenamingTreeProgram` implements arbitrary represented
finite index maps under lambda/kappa. `DecorationCompositionTreeProgram`
composes both decorations and their indexed lists. Each has exact execution
proofs on checked data. `DecorationSubstitutionTreeProgram` now also realizes
capture-avoiding substitution, including exact agreement with
`CutDecoration.substZero`. The quoted substitution stores one replacement and
binder lifts; variable lookup performs the needed verified renaming.
`DecorationListOperationsTreeProgram` reuses the existing application and
projection-chain programs on executable decoration data, and verifies length
and prefix removal for the ignored-argument cases. Certificate execution and
identity comparison remain on the critical path.

## Normalization execution

`IgnoredNormalTreePrograms` realizes projection top flags, residual codomains,
ignored-prefix construction, Scott subtraction, and `ignoredPrefixNormal`.
`NormalizationWork` factors projected beta/drop/arrow steps into finite work
items whose leaves resume a smaller certificate. The work-item encoding
retains all operands, with no reconstruction of indexed source programs.

`NormalizationExecutionTreeProgram` defines all 13 certificate clauses and
four recursive modes. The resolution and projection-traversal modes have
exact execution proofs assuming execution of the child certificate. The mutual induction for single/list certificates is now complete, including
ignored prefixes and all projected beta/drop/arrow cases. The exported
`normalizationProgram_executes` computes exactly the host normal tree from
a checked executable certificate and its source program. Identity comparison
and final checked-descriptor assembly remain.

`EtaCompareTreeProgram` now implements both eta and identity comparison,
with exact agreement at every fuel. Its list mode rejects unequal argument
lengths. Lambda and kappa cases use the checked index-list extension and
normal-tree renaming programs. Final checked-descriptor assembly remains.
