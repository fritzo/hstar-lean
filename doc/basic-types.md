# Basic type proof guide

The source specification is the private Pomagma `types.theory`, interpreted
using the corrected `closures.theory`. Every concrete cast here must have a
finite SKJ definition. Equality is contextual H* equality of definable
behaviors; only A's specification uses the observation completion.

## Module boundaries

| Layer | Modules | Responsibility |
| --- | --- | --- |
| Data | `DataConstructors`, `ConstructorMerging`, `Combinators`, `Algebra` | F, INL, INR, PAIR and application laws, without casts |
| Operational closure | `DefinableClosure`, `TypeIntersection` | Finite V/P, operational leastness and comparison on fixed points |
| Exact A elimination | `AApplications` | Head-context supremum rules and shared exact-section density |
| Raw concrete casts | `Boool`, `AlgebraicCasts`, `AlgebraicTypes` | Finite transports, rejection, naturality and closure |
| Shared polynomial proof | `PolynomialShape`, `PolynomialCasts`, `PolynomialRounding`, `PolynomialClosure`, `PolynomialData` | Handler signatures, finite observations and shared-section rounding |
| Narrowed concrete types | `Unit`, `Bool`, `Prod`, `Maybe`, `Sum` | Exact definitions, inhabitants, range and comparison rules |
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

`intersection_fixed_iff` (in the Behavior namespace) establishes
P as a common interface: a disambiguator is only required
to be prefixed at a proposed inhabitant, not to be a closure globally. A
range theorem then turns pointwise comparisons on constructor families into
a comparison after casting. Record any further reusable hypotheses as the
individual type proofs expose them. A generic dispatch theorem for larger
families `A f` is a future question; neither polynomial naturality nor closure
alone proves that arbitrary outputs are constructor joins.

The [active plan](proof-plan.md) tracks the single next obligation. Historical
advice and generator completeness questions are not premises of these proofs.

## UNIT and BOOL checkpoint

In `Hstar.Observation.Behavior`, `unitCast_range` and `boolCast_range` state
the theory's exact case splits. `unitCast_fixed_iff` and `boolCast_fixed_iff`
classify inhabitants; `closure_unitCast` and `closure_boolCast` prove the V
rules. `join_identity_le_unitCast` supplies UNIT's lower bound. The exact
finite definitions are `Term.unitCast` and `Term.boolCast`, using the P term
`Term.intersection`. BOOL's disambiguator fixes four BOOOL values and raises
J to TOP (`boolCast_join`); the input-side BOT clause follows from extensivity.

`comp_le_iff_of_idempotent` reduces comparisons after a cast to comparisons
on its fixed points. Specializations `unitCast_comp_le_iff` and
`boolCast_comp_le_iff` give equivalences, hence the theory's inference rules.
No join-preservation hypothesis is placed on f or g. This is the first shared
dispatch pattern; it does not yet classify a broader family of A callbacks.

Review commands:

```sh
lake build
lake env leanchecker Hstar.Unit
lake env leanchecker --fresh Hstar.Unit
lake env leanchecker Hstar.Bool
lake env leanchecker --fresh Hstar.Bool
lake env lean --stdin <<'LEAN'
import Hstar.Unit
import Hstar.Bool
#print axioms Hstar.Observation.Behavior.intersection_fixed_iff
#print axioms Hstar.Observation.Behavior.comp_le_iff_of_idempotent
#print axioms Hstar.Observation.Behavior.unitCast_range
#print axioms Hstar.Observation.Behavior.unitCast_comp_le_iff
#print axioms Hstar.Observation.Behavior.boolCast_range
#print axioms Hstar.Observation.Behavior.boolCast_comp_le_iff
LEAN
```

The P and generic comparison interfaces use `propext` and `Quot.sound`.
The UNIT/BOOL range and comparison theorems additionally use `Classical.choice`.
Kernel replay uses Lean's kernel.

## PROD and constructor density checkpoint

`Term.prodCast` is the exact P/PROOD/projection expression. In the Behavior
namespace, `prodCast_range` reconstructs every proper output from its two
projections; `prodCast_fixed_iff` gives exactly TOP or a pair. Constructor
inhabitants, `prodCast_bot`, `prodCast_pair_join`, `closure_prodCast`, and
`prodCast_comp_le_iff` cover the remaining theory rules. Pair-join merging
is deliberately stronger than joining two pairs, since it can add cross-field
observations. No claim that PROD preserves joins is made.

The shared rounding certificate now retains `Polynomial.ConstructorJoin`:
actual finite constructor joins with their tags, payload lists, and evaluation
contracts. `round_closed_constructed` strengthens the original `round_closed`
interface, which remains available. `Cast.le_of_constructor_joins` bounds
valid raw outputs by bounding those finite constructor joins below them.
This suffices for `rawProod_le_pair`; the narrowed P constraint supplies the
opposite inequality. The raw output need not itself be a finite join.

`PolynomialData` additionally requires `Cast.TraceCover`, supplied for each
of the three actual A casts by the exact A trace theorem. Its
`constructor_join_profile_cover`, `constructor_join_context_density`, and
`context_le_of_constructor_joins` transfer coverage through arbitrary
contexts using directed finite joins. This stronger contract preserves one
witness across all duplicated uses. Definable least-upper-bound statements
alone would not supply the trace-cover premise.

Review commands:

```sh
lake build
lake env leanchecker Hstar.Prod
lake env leanchecker --fresh Hstar.Prod
lake env lean --stdin <<'LEAN'
import Hstar.Prod
#print axioms Hstar.Observation.Behavior.prodCast_range
#print axioms Hstar.Observation.Behavior.prodCast_bot
#print axioms Hstar.Observation.Behavior.prodCast_pair_join
#print axioms Hstar.Observation.Behavior.prodCast_comp_le_iff
#print axioms Hstar.Polynomial.round_closed_constructed
LEAN
```

These theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

## MAYBE and SUM checkpoint

`Term.maybeCast` and `Term.sumCast` implement the exact theory expressions,
using finite factored handler callbacks. In the Behavior namespace,
`maybeCast_range` and `sumCast_range` extract payloads from the cast result;
`maybeCast_fixed_iff` and `sumCast_fixed_iff` classify their inhabitants.
`maybeCast_inr_join`, `sumCast_inl_join`, and `sumCast_inr_join` merge same-tag
payloads; `maybeCast_mixed` and `sumCast_mixed` reject mixed tags.
`closure_maybeCast`, `closure_sumCast`, `maybeCast_comp_le_iff`, and
`sumCast_comp_le_iff` finish the closure and comparison rules.

The common proof pattern is now concrete: a proper fixed raw output is
covered by directed finite constructor joins. The disambiguator merges any
two admitted payloads. Induction merges a finite join into one constructor;
context density transports that statement through payload extraction and
reconstruction, preserving every duplicated demand in one witness. The
empty join uses a constructor-BOT baseline, after selecting an inhabited
tag. This is stronger than naturality alone, and does not require arbitrary
contexts to preserve binary joins. Both tagged proofs reuse the finite
`mergePayload` callback in `ConstructorMerging`.

Review commands:

```sh
lake build
lake env leanchecker Hstar.Maybe
lake env leanchecker --fresh Hstar.Maybe
lake env leanchecker Hstar.Sum
lake env leanchecker --fresh Hstar.Sum
lake env lean --stdin <<'LEAN'
import Hstar.Maybe
import Hstar.Sum
#print axioms Hstar.Observation.Behavior.maybeCast_range
#print axioms Hstar.Observation.Behavior.maybeCast_comp_le_iff
#print axioms Hstar.Observation.Behavior.sumCast_range
#print axioms Hstar.Observation.Behavior.sumCast_comp_le_iff
#print axioms Hstar.Polynomial.constructor_join_context_density
#print axioms Hstar.Polynomial.context_le_of_constructor_joins
LEAN
```

These final results use only `propext`, `Classical.choice`, and `Quot.sound`.
