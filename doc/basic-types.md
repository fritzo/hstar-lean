# Basic type proof guide

The concrete rules of Pomagma's `types.theory` have checked counterparts,
including the recursive numeral rules. Import `Hstar.BasicTypes` for the
full interface. [types-review.md](types-review.md) maps the source rules to
exact theorem names and reproduction commands; [polymorphic-types.md](polymorphic-types.md)
explains the raw polynomial proofs. The [active plan](proof-plan.md) records
current status and the boundaries of future generalization.

## Module boundaries

| Layer | Modules | Responsibility |
| --- | --- | --- |
| Data | `DataConstructors`, `ConstructorMerging`, `Combinators`, `Algebra` | F, CI, INL, INR, PAIR and payload-join callbacks, without casts |
| Operational closure | `DefinableClosure`, `TypeIntersection` | Finite corrected V/P, leastness and comparison on fixed points |
| Exact A elimination | `AApplications` | Head-context supremum rules and shared exact-section density |
| Raw concrete casts | `Boool`, `Boox`, `AlgebraicCasts`, `AlgebraicTypes` | Finite transports, rejection, naturality and closure |
| Shared polynomial proof | `PolynomialShape`, `PolynomialCasts`, `PolynomialRounding`, `PolynomialClosure`, `PolynomialData` | Handler signatures, constructor certificates and directed observation covers |
| Generic closures | `PolynomialErasure`, `PolynomialTypes`, `TypeClosure`, `ClosureTypeCodes` | Every finite polynomial signature, hereditary arrows, certified atoms, and recursion within closures |
| Narrowed concrete types | `Unit`, `Bool`, `Box`, `Prod`, `Maybe`, `Sum` | Inhabitants, exact range, merging/rejection and comparison rules |
| Recursive types | `Nuum`, `Num` | Least-fixed-point contracts, partial values, infinity and PRED/SUCC |
| Review interface | `BasicTypes`, `TypeExamples` | Earlier DIV/SEMI bridges, TOP/I/V, and counterexamples to excessive generalization |

Keep concrete evaluation equations close to the corresponding finite terms.
Extend shared interfaces when successive proofs expose a common contract.
`Hstar.lean` still imports every proof module; the separate `BasicTypes` entry
point avoids requiring unrelated reconstruction results directly.

The zero-, one-, and two-field tuple family is described in
[tuple-types.md](tuple-types.md), including the distinction between raw
BOOX/PROOD choices and disambiguated BOX/PROD payloads.

## Reusable patterns observed

**Prefixed disambiguators.** `intersection_fixed_iff` requires only
`a x ≤ x ∧ d x ≤ x`. The disambiguator d need not be a closure. This explains
why the P definitions can be used directly without proving global properties
of every callback. `comp_le_iff_of_idempotent` then derives comparison after
a cast from comparison on its fixed points, with no join assumption on f/g.

**Erasure, envelopes, and rounding.** Erasure into SEMI rejects inputs outside
a proper constructor envelope. Within that envelope, exact-section density
and finite rounding retain one shared section through every payload use.
`Polynomial.ConstructorJoin` records actual tags, payload lists, and evaluation
equations. `round_closed_constructed` retains that certificate; the earlier
`round_closed` naturality interface remains available.

**Exact coverage through contexts.** `Cast.le_of_constructor_joins` suffices
for the upper half of BOX and PROD reconstruction. MAYBE/SUM additionally use
`Cast.TraceCover`, supplied by the actual A trace theorem. Directed finite
constructor joins cover arbitrary program contexts, preserving one witness
across duplication. A least-upper-bound statement restricted to definable
bounds would not supply this stronger contract.

**Merging and reconstruction.** The tagged disambiguators merge any two
admitted payloads. Induction merges a finite constructor join into one value;
context density transports this result through payload extraction and
reconstruction. The empty join needs a constructor-BOT baseline after
selecting an inhabited tag. BOX and PROD instead get the reconstruction lower bound
directly from their P constraint. Extract payloads after casting: a cast can
enlarge them.

**Recursive closure and mutual leastness.** Unfolding an outer P immediately
supplies extensivity and idempotence for NUUM/NUM. NUUM's infinity proof uses
finite unfoldings. NUM/SUCC are tied with one finite diagonal fixed point;
`numCast_eq_fixed_body` separately proves the original FIX leastness when the
resulting SUCC is held fixed. SUCC always produces a NUM inhabitant, so its
own infinite chain is an inhabitant by unfolding.

## Generic closure results and boundaries for dispatch

`PolynomialTypes` now supplies a finite A generator for every finite
polynomial signature. `PolynomialErasure` proves rejection uniformly, so the
generic closure theorem has no signature-specific rejection premise.
`ClosureTypeCodes` closes this family under certified atoms, hereditary
arrows, and recursion within closures. See [the generic proof guide](generic-type-closures.md)
for the exact grammar and its finite compilation.

General mixed-variance binding under a fresh A remains separate. The grammar
does not yet encompass the bound atom inside a Church numeral handler's
payload domain. Generic dispatch also still needs exact inhabitants and
payload merging: naturality and closure alone do not classify inhabitants.

`TypeExamples` proves that BOOL, BOX, MAYBE, SUM, and PROD do not preserve binary
joins. The product witness distinguishes a correlated join of (K,K) and
(F,F) from the pair of its joined projections. Constructor TOP payloads remain
valid data; PROD raises BOT to PAIR BOT BOT. Preserve those distinctions in
future generalizations. Equality remains contextual H* equality of definable
behaviors. For application on the union completion and the scope of the
model comparison, see [completed observations](completed-observations.md).
