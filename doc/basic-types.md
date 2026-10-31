# Basic type proof guide

The source specification is the private Pomagma `types.theory`, interpreted
using the corrected `closures.theory`. Every concrete cast here must have a
finite SKJ definition. Equality is contextual H* equality of definable
behaviors; only A's specification uses the observation completion.

## Module boundaries

| Layer | Modules | Responsibility |
| --- | --- | --- |
| Data | `DataConstructors`, `Combinators`, `Algebra` | F, INL, INR, PAIR and application laws, without casts |
| Operational closure | `DefinableClosure` | Finite V and operational leastness; concrete P interface will build here |
| Exact A elimination | `AApplications` | Head-context supremum rules and shared exact-section density |
| Raw concrete casts | `Boool`, `AlgebraicCasts`, `AlgebraicTypes` | Finite transports, rejection, naturality and closure |
| Shared polynomial proof | `PolynomialShape`, `PolynomialCasts`, `PolynomialRounding`, `PolynomialClosure` | Handler signatures, finite observations and shared-section rounding |
| Narrowed concrete types (planned) | `Unit`, `Bool`, `Prod`, `Maybe`, `Sum` | Exact definitions, inhabitants, range and comparison rules |
| Recursive types (planned) | Separate numeral modules | NUUM and mutually dependent NUM/SUCC/PRED contracts |

Existing module and theorem names stay stable. Add focused modules as proofs
arrive; do not move the large A implementation or create empty type modules.
`Hstar.lean` remains the full-library build entry point. The
[module index](modules.md) describes the older reconstruction and compiler
modules needed by the completed A proof and independent results.

## Contracts for each new type

1. Define the exact finite term from the theory and prove its modular
   evaluation equation. A host function or chosen representative is not enough.
2. Prove the constructor inhabitants and closure properties.
3. Prove the exact range rule on every input, including BOT and TOP. Preserve
   input-side BOT premises where the theory uses them.
4. Derive comparison/dispatch from that range, without assuming arbitrary
   functions preserve joins in their arguments.
5. Record final theorem names, build/replay commands and axiom dependencies.

For payload types, constructor TOP payloads remain legitimate data. Extract
payloads after casting: raw casts may enlarge a payload. PROD raises BOT to
PAIR BOT BOT and its disambiguator deliberately merges pair fields; keep a
shared witness through duplicated variables while proving this behavior.

## Patterns and future generalization

The established polynomial interface already separates concrete transports
from a common structural proof. Useful ingredients are a proper constructor
envelope, an erasure into SEMI, exact shared-section density, and finite
rounding followed by contextual approximation. See
[polymorphic-types.md](polymorphic-types.md) for checked theorem names.

Next investigate P as a common interface: a disambiguator is only required
to be prefixed at a proposed inhabitant, not to be a closure globally. A
range theorem then turns pointwise comparisons on constructor families into
a comparison after casting. Record any further reusable hypotheses as the
individual type proofs expose them. A generic dispatch theorem for larger
families `A f` is a future question; neither polynomial naturality nor closure
alone proves that arbitrary outputs are constructor joins.

The [active plan](proof-plan.md) tracks the single next obligation. Historical
advice and generator completeness questions are not premises of these proofs.
