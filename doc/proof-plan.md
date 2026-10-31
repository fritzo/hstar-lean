# Current proof plan: basic types

A definability is complete (`f88067c`). The finite witness realizes exactly
`Completion.A`, not only a definable upper bound. Its completed dependency
plan is in [a-proof.md](a-proof.md), with reproduction commands and semantic
scope in [a-review.md](a-review.md). Earlier research logs are historical;
they do not describe outstanding premises of the A theorem.

The active goal is to validate the rules in Pomagma's `types.theory` using
finite SKJ definitions in concrete contextual H* semantics. The corrected
`closures.theory` is authoritative for V and P. Sibling repositories supply
specifications and mathematical context, not build dependencies.

## Checked starting point

- DIV and SEMI: exact ranges and fixed points.
- BOOOL: exactly BOT, K, F, J, TOP; a closure preserving binary joins.
- Concrete P: exact prefixed-point interface, with no closure assumption
  on either operand. UNIT and BOOL: exact ranges, inhabitants, and comparison rules.
- MAAYBE, SUUM, PROOD: raw A casts are closures preserving binary joins;
  constructor inhabitants and SEMI rejection outside proper envelopes.
- MAYBE and SUM: exact tag/payload ranges, constructor inhabitants, same-tag
  merging, mixed-tag rejection, and comparison rules.
- PROD: exact pair/TOP range, reconstruction, BOT raising, pair-field merging,
  and comparison on inhabitants. Finite rounding retains constructor tags/payloads.

See [basic-types.md](basic-types.md) for module boundaries and proof contracts,
and [polymorphic-types.md](polymorphic-types.md) for the raw cast proofs.
Closure and naturality alone do not establish an advertised constructor
classification. Each new case split must be proved for every definable input.

## Dependency plan

1. Concrete P interface: `P a d = V (a ⊔ d)`, with fixed points exactly
   `a x ≤ x ∧ d x ≤ x`; the disambiguator d need not be a closure.
2. UNIT and BOOL: use the existing finite SEMI/BOOOL classifications;
   establish inhabitants, exact case splits, and comparison rules.
3. PROD: establish pair inhabitants, `PROD BOT = PAIR BOT BOT`, and pair-join
   merging, then reconstruct every proper output from its two projections.
4. MAYBE and SUM: establish same-tag payload merging and mixed-tag rejection,
   then exact range and comparison rules. Extract payloads from cast outputs.
5. NUUM, then NUM/SUCC/PRED: formalize recursive definitions, finite unfolding
   contracts, partial values and infinity before claiming whole-range rules.

**Next obligation:** define NUUM by its operational least fixed point and
prove its closure, join preservation, finite constructors, and infinite INR
chain. Then tie NUM/SUCC's recursive definitions explicitly and validate the
PRED/SUCC and range rules, including partial numerals and infinity.

## Shared patterns to record

As one-off proofs land, record their exact reusable hypotheses and limits.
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
