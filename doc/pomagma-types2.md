# Generic type-rule prototype

The source is in the sibling checkout at `pomagma/theory/types2.theory`.
It is included in `make lean-test` and in the experimental `skja2`
Surveyor theory. Every source theory file shares the single `verify_rule`
tactic in `PomagmaVerify.Rules`. The new database predicates are unary,
with negated counterparts added selectively (`NADDITIVE`, `NISCTOR`,
`NISNULLARYCHOICE`) where contrapositive Horn clauses carry deductive value.
Existing order and application symbols still take two arguments.

## Soundness

The verifier interprets each source sequent over the concrete contextual
observation model, translates binders through Pomagma's abstraction
translator, and checks the resulting Lean theorem and its axiom set.
A certificate describes a particular term in that interpretation.
For example, a head-repair certificate names the source head, the
signature, and the result of the checked repair function. A range cover
provides an explicit list of parameterized families that cover every
cast output. A pair at an existing application or composition node can
carry several fields without requiring a dense binary predicate.
Certificate creation and propagation in a running Surveyor are separate
from the source audit.

The implementation is in [GenericTypes.lean](../Hstar/Pomagma/GenericTypes.lean).
[GenericTypeExamples.lean](../Hstar/Pomagma/GenericTypeExamples.lean)
certifies finite family covers for all nine legacy comparison casts.
The examples use the existing proved range statements to validate the
covers. The generic comparison rule itself uses only its cover premise
and the comparison of the packed probes.

The [generator closure criterion](a-generator-closure.md#pairwise-composition-and-source-rules)
adds rules for composition of additive casts and for closure of certified
covariant or contravariant generators whose casts preserve binary joins.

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
  behavior. Equal handler counts also have a commutation rule.
- Type application is sound for one bound variable and arbitrary
  closure literals. The primitive typing rules supply a basis for
  simple codes. Closure, strictness, and join preservation of raw
  generators use their separate structural certificate.
- The recursive rules derive closure, unfolding under closure
  preservation, fixed-point membership under a preserved closure
  invariant, and guarded constructor equations. Deriving the named
  numeral definitions, their exact successor and predecessor
  reconstruction laws, and their exceptional operations solely from
  this interface is a separate migration check.

This is completeness of particular semantic interfaces. Full derivability
of every legacy clause would also require explicit alias bridges and
proofs of certificate availability for the legacy definitions. The
existing theory is retained as a regression suite. The combined audit
does not establish that removing it preserves Surveyor's observable
inferences. In particular, source checking does not show that a required
application node is present in a bounded graph, or that the runtime
scheduler finds all applicable certificate instances.

## Review commands

From the Pomagma checkout, using its Python environment:

```sh
make lean-test HSTAR_LEAN=../hstar-lean
POMAGMA_DEBUG=1 python -m pytest pomagma/theory/validation_test.py pomagma/compiler/lean_test.py -q
POMAGMA_COMPILER_TARGET=micro python -m pomagma.compiler test-compile pomagma/theory/types2.theory
```

The last command prints the inference programs without running Surveyor.
The parser test checks the application rule's two premises (`CODEPAIR` and
the `LESS` bound on the arrow cast) and the conclusions of the range
clauses. Each ordinary Horn sequent has one conclusion. The displayed range
sequents use several alternatives.

The combined audit passed 543 sequents, including all `types2.theory` entries
(defining equations, `TYPEARR`/`GENARROW` boundary and `A`-collapse laws,
`CODEGEN ∘ TYPEARR` bridges to `GENARROW`, `GENARROW` BOT/TOP reflection,
`MU C BOT BOT = BOT`, `ADDITIVE` base cases and closure, `CASTGEN` propagation
over joinable `CODE`s, signature hierarchy bridges, and `W`/`B`/`C`/`S`
combinator rules), plus `W DIV = DIV` in `closures.theory` and the `A` arity
mismatch equations in `a.theory`. The parser and compiler
tests passed, including `backend_test.py` optimization of `types2.theory`.
A focused Lean regression also specializes the compatibility test to the 24
polynomial-to-polynomial DIV equations in `types.theory`. These checks leave
the legacy file and all Surveyor configuration files in place.

The reducer validation suite also discovers `types2.theory`. Code casts
are spelled as applications of `A` to a generator in the source, and the
new prototype constants are listed in the reducer's `SKIP_VALIDATION` set.
Lean checks the defining equations, conditional rules, and cast laws.
