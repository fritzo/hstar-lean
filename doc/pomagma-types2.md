# Generic type-rule prototype

The source is in the sibling checkout at `pomagma/theory/types2.theory`.
It is included in `make lean-test` and in the `skja2` Surveyor theory.
Every source theory file shares the single `verify_rule` tactic in
`PomagmaVerify.Rules`.

The theory uses six type-level nullary combinators (`ARROW`, `GENARROW`,
`G0`, `G1`, `G2`, `MU`) and eight unary predicates (`ADDITIVE`,
`NADDITIVE`, `CLOSURESTEP`, `COV`, `CONTRA`, `CASTGEN`, `ISGENHANDLER`,
`ISPOLY`), replacing the earlier paired-code and `IS*` certificate
predicates (`TYPEVAR`, `TYPELIT`, `TYPEARR`, `CODEGEN`, `EXACT`, `CODE`,
`CODEPAIR`, `SIMPLECODE`, and the 13 `IS*` relations). Every rule in
`types2.theory` has at most two free variables (no cubic rules) and uses
no `PAIR`-wrapped certificates. Existing order and application symbols
still take two arguments.

## Soundness

The verifier interprets each source sequent over the concrete contextual
observation model, translates binders through Pomagma's abstraction
translator, and checks the resulting Lean theorem and its axiom set.

The source-facing Lean definitions and theorems are in
[GenericTypes.lean](../Hstar/Pomagma/GenericTypes.lean) (and
[Binder.lean](../Hstar/Pomagma/Binder.lean) for `a.theory`):

- **Function and generator arrows**: `ARROW` (`Algebra.denote .typeArrow`)
  supplies closure, additivity, strictness, and `CLOSURESTEP` laws for
  function types. `GENARROW` (`generatorArrow`) lifts arrows into
  admissible-pair generators, with constant-domain lifting
  (`a_generatorArrow_const_dom`), right-projection shift
  (`comp_a_generatorArrow_k`), and BOT/TOP reflection.
- **Polynomial generator steps**: `G0` (`genStep0 = GENARROW F`),
  `G1` (`genStep1 = GENARROW (K B)`), and
  `G2` (`genStep2 = GENARROW (K (B o B))`) build raw polynomial cast
  generators directly without pair wrapping (`G0 K` for `SEMI`,
  `G1 K` for `BOOX`, `G2 K` for `PROOD`, `G0 (G0 K)` for `BOOOL`,
  `G0 (G1 K)` for `MAAYBE`, `G1 (G1 K)` for `SUUM`, `G0 (G2 K)` for
  `LIST_LAYER`).
- **Flat inductive predicates**: `ISGENHANDLER` (`IsGenHandler`) tracks
  handler arities 0, 1, 2, 3, ... (`F`, `K B`, `K (B o B)`, and inductive
  composition with `B`), driving cross-arity `DIV` composition laws
  (`a_genStep_comp_div`, `a_genStep2_comp_div`). `ISPOLY` (`IsPolyGen`)
  inductively certifies polynomial generators from `K` via `G0`/`G1`/`G2`,
  driving same-handler-count `COMP = P` intersection laws and constructor
  inhabitation.
- **Flat erasure, envelopes, and `UNIT`**: Zero-`PAIR` erasure and
  envelope-rejection laws cover `G1 K`, `G2 K`, `G0 (G0 K)`, `G0 (G1 K)`,
  `G1 (G1 K)`, and `G0 (G2 K)` directly. `UNIT` is represented without an
  extra nullary as `COMP SEMI CB` (`comp_semi_cb_eq_unit`,
  `comp_semi_cb_cases`, `comp_semi_cb_cover`).
- **Composition of closures**: for closures `a` and `b`, the comparison
  `b ∘ a ≤ a ∘ b` gives `a ∘ b = P a b` (`comp_eq_intersection_of_swap_le`).
  With `b = SEMI`, it suffices for SEMI to fix `a BOT` and `a I`: the
  remaining inhabitant is TOP, which both closures fix (`comp_semi_eq_intersection`).
- **Closures and `MU`**: `COMP V P = P` (`comp_closure_intersection`),
  `COMP V MU = MU` (`comp_closure_closedFixedPoint`),
  `APP f (APP MU f) <= APP MU f` (`app_closedFixedPoint_le`), and
  `APP f I <= APP MU f` (`app_identity_le_closedFixedPoint`), alongside
  `CLOSURESTEP` unfolding and least-prefixed-closure induction.

The [generator closure criterion](a-generator-closure.md#pairwise-composition-and-source-rules)
supplies `COV`/`CONTRA`/`ADDITIVE` closure and composition rules for
general `CASTGEN` generators. [GenericTypes.lean](../Hstar/Pomagma/GenericTypes.lean)
and [GenericTypeExamples.lean](../Hstar/Pomagma/GenericTypeExamples.lean)
also retain the general semantic theorems for arbitrary finite polynomial
signatures: exact erasure envelopes, finite head repair, exact range
covers for all nine legacy comparison casts, and the finite DIV
compatibility test specialized to all 24 polynomial-to-polynomial DIV
equations in `types.theory`.

## Completeness and migration

- Polynomial erasure has an exact envelope for every finite total
  signature. Erasure is below identity exactly when the input is below
  the join of the constructors with greatest payloads. Every invalid
  input goes to the greatest behavior. Finite head repair has an exact
  equation and a monotone lower-bound rule.
- Exact polynomial casts classify their outputs into the greatest
  behavior, bottom where admitted, and single constructors. The checked
  merge rule gives joined fields for equal tags and the greatest
  behavior for unequal tags. The nullary raw case classifies all finite
  tags by a subset, so it also allows a join of distinct choices.
- For an exact range cover, comparing packed probes is equivalent to
  comparing the two functions on the entire cast range. Individual
  family comparisons are recoverable by projection from the probe.
  The theorem does not require either compared function to preserve
  joins.
- Raw polynomial composition has an exact finite test for absorption
  to DIV, the cast that maps every nonbottom value to the greatest
  behavior. Equal handler counts also have a commutation and intersection
  (`COMP = P`) rule.
- The recursive rules derive closure, prefixedness (`f (MU f) <= MU f`,
  `f I <= MU f`), unfolding under `CLOSURESTEP`, and leastness among
  closures prefixed by `f`. Deriving the named numeral definitions, their
  exact successor and predecessor reconstruction laws, and their
  exceptional operations solely from this interface is a separate
  migration check.

The legacy `types.theory` is retained as a regression suite. Source
checking verifies semantic soundness over `Behavior`; it does not by
itself guarantee that a given subterm falls within a bounded Surveyor
E-graph's PCFG sampling frontier.

## Review commands

From the Pomagma checkout, using its Python environment:

```sh
make lean-test HSTAR_LEAN=../hstar-lean
POMAGMA_DEBUG=1 python -m pytest pomagma/theory/validation_test.py pomagma/compiler/lean_test.py -q
POMAGMA_COMPILER_TARGET=micro python -m pomagma.compiler test-compile pomagma/theory/types2.theory
```

The last command prints the inference programs without running Surveyor.
`lean_test.py` checks that `types2.theory` stays within the `skja2`
signature and has no rules with more than two free variables.

The combined audit passed 548 sequents (0 failed), including all
`types2.theory` entries, `Y CB = I` in `sk.theory`, `W DIV = DIV` in
`closures.theory`, and `COMP A K = APP CI TOP`, `COMP A B = APP CI TOP`,
`APP A WB = TOP`, and the `A` arity mismatch equations in `a.theory`.
The reducer validation suite discovers `types2.theory`; its six type-level
nullaries (`ARROW`, `GENARROW`, `G0`, `G1`, `G2`, `MU`) are listed in
`SKIP_VALIDATION` while Lean audits all defining equations, conditional
rules, and cast laws.
