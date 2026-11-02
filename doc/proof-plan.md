# Completed milestones: A characterization and concrete types

A has three checked characterizations: the specified completed pair
supremum, the unique solution of a finite algebraic specification, and an
explicit finite closed term built from S, K, J, and application. For the
precise statements and terminology, see [A characterizations](a-characterizations.md).
Several named A-generated types are also proved to be closures directly.

A definability is complete (`f88067c`). The finite witness realizes exactly
`Completion.A`, not only a definable upper bound. Its completed dependency
plan is in [a-proof.md](a-proof.md), with reproduction commands and semantic
scope in [a-review.md](a-review.md). Earlier research logs are historical;
they do not describe outstanding premises of the A theorem.

The basic type milestone validates the rules in Pomagma's `types.theory`
using finite SKJ definitions in concrete contextual H* semantics. The corrected
`closures.theory` is authoritative for V and P. Sibling repositories supply
specifications and mathematical context, not build dependencies.

## Completed basic type dependency path

1. Concrete P fixed-point interface and comparison on fixed points.
2. UNIT/BOOL: exact inhabitants, ranges and comparison rules.
3. PROD: constructor certificates, projection reconstruction and BOT raising.
4. MAYBE/SUM: exact constructor covers through arbitrary contexts, tag
   separation, payload merging and output reconstruction.
5. NUUM: operational least fixed point, closure, join preservation and infinity.
6. NUM/SUCC/PRED: finite mutual knot, original FIX leastness, exact range,
   predecessor/successor identity and infinite successor inhabitant.
7. Full source-rule correspondence, DIV/SEMI A bridges, TOP/I/V, and checked
   counterexamples to join preservation for the narrowed casts.

The [type review guide](types-review.md) maps every source rule to checked
statements and gives reproduction commands. [basic-types.md](basic-types.md)
explains the file split and shared patterns; [polymorphic-types.md](polymorphic-types.md)
retains the raw polynomial argument. No open premise remains for these
particular type rules.

**Verification complete:** `lake build`, ordinary and fresh
`lake env leanchecker Hstar.TypeExamples`, and the recorded axiom audit all
passed. The focused UNIT, BOOL, PROD, MAYBE, SUM, NUUM, and NUM modules also
passed fresh replay. The combined audit uses only standard Lean axioms.

There is no remaining proof obligation for this basic-type milestone.
A theorem for arbitrary `A f` is not claimed; broader type families and
an explicit scope for generic dispatch remain separate questions.

## Completed algebraic characterization of A

`ALeastness.lean` proves that the current A callback bound, composition test,
and argument-position inequality force every concrete definable candidate
below the intended A. Existing admissible-pair inclusion then gives equality
with the specified completed supremum. The proposed `A PAIR = A` equation
already follows from the current trailing-argument rule. See
[a-leastness.md](a-leastness.md) for exact hypotheses and review commands.

This completes the finite universal Horn characterization of A in the
concrete observational algebra. The proof uses the existing constructor
rounding theorem. Whether the single pair equation can replace the general
argument-position inequality is a separate question about a smaller
specification; it is not a missing premise of the completed characterization.

Verification passed: full build, ordinary and fresh replay of `Hstar.ALeastness`
and `Hstar.ALeastnessExamples`, and axiom audits using only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`.

## Shared patterns and future work

The proof guide records the reusable hypotheses and limits of the one-off proofs.
Promising patterns include erasure to SEMI, constructor envelopes, finite
rounding with one shared section, closure of a disambiguator, and deriving
comparison rules from range theorems. A generic dispatch theorem for broader
families `A f` is a future direction, not an assumption or immediate target.
Avoid identifying all natural values with constructor joins without proof,
and never distribute an arbitrary function over joins in its argument.

## Verification and boundaries

Each milestone should provide finite definitions, exact theorem names,
`lake build`, fresh kernel replay, and axiom inspection. No added calculus
axioms or unchecked shortcuts. Application on arbitrary completed elements,
comparison with a specified Scott/D∞ model, and equality with the original
Simple/generated candidates remain separate questions. See
[completed-observations.md](completed-observations.md) and the A review guide.
