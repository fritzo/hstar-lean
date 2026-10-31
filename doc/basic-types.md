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
| Data | `DataConstructors`, `ConstructorMerging`, `Combinators`, `Algebra` | F, INL, INR, PAIR and payload-join callbacks, without casts |
| Operational closure | `DefinableClosure`, `TypeIntersection` | Finite corrected V/P, leastness and comparison on fixed points |
| Exact A elimination | `AApplications` | Head-context supremum rules and shared exact-section density |
| Raw concrete casts | `Boool`, `AlgebraicCasts`, `AlgebraicTypes` | Finite transports, rejection, naturality and closure |
| Shared polynomial proof | `PolynomialShape`, `PolynomialCasts`, `PolynomialRounding`, `PolynomialClosure`, `PolynomialData` | Handler signatures, constructor certificates and directed observation covers |
| Narrowed concrete types | `Unit`, `Bool`, `Prod`, `Maybe`, `Sum` | Inhabitants, exact range, merging/rejection and comparison rules |
| Recursive types | `Nuum`, `Num` | Least-fixed-point contracts, partial values, infinity and PRED/SUCC |
| Review interface | `BasicTypes`, `TypeExamples` | Earlier DIV/SEMI bridges, TOP/I/V, and counterexamples to excessive generalization |

Keep concrete evaluation equations close to the corresponding finite terms.
Extend shared interfaces when successive proofs expose a common contract.
`Hstar.lean` still imports every proof module; the separate `BasicTypes` entry
point avoids requiring unrelated reconstruction results directly.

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
for the upper half of PROD reconstruction. MAYBE/SUM additionally use
`Cast.TraceCover`, supplied by the actual A trace theorem. Directed finite
constructor joins cover arbitrary program contexts, preserving one witness
across duplication. A least-upper-bound statement restricted to definable
bounds would not supply this stronger contract.

**Merging and reconstruction.** The tagged disambiguators merge any two
admitted payloads. Induction merges a finite constructor join into one value;
context density transports this result through payload extraction and
reconstruction. The empty join needs a constructor-BOT baseline after
selecting an inhabited tag. PROD instead gets the reconstruction lower bound
directly from its P constraint. Extract payloads after casting: a cast can
enlarge them.

**Recursive closure and mutual leastness.** Unfolding an outer P immediately
supplies extensivity and idempotence for NUUM/NUM. NUUM's infinity proof uses
finite unfoldings. NUM/SUCC are tied with one finite diagonal fixed point;
`numCast_eq_fixed_body` separately proves the original FIX leastness when the
resulting SUCC is held fixed. SUCC always produces a NUM inhabitant, so its
own infinite chain is an inhabitant by unfolding.

## Boundaries for future generic dispatch

A generic theorem for larger families `A f` remains a future question. The
current finite polynomial signatures and exact constructor covers are proved
interfaces, not hypotheses assumed for arbitrary callbacks. A useful next
abstraction would need explicit synthesis/coverage contracts and a treatment
of payload merging; naturality and closure alone do not classify inhabitants.

`TypeExamples` proves that BOOL, MAYBE, SUM, and PROD do not preserve binary
joins. The product witness distinguishes a correlated join of (K,K) and
(F,F) from the pair of its joined projections. Constructor TOP payloads remain
valid data; PROD raises BOT to PAIR BOT BOT. Preserve those distinctions in
future generalizations. Equality remains contextual H* equality of definable
behaviors; application on arbitrary completed elements and comparison with a
specified Scott/D∞ model are separate questions.
