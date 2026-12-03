# Hereditary A closure and typed readback

The raw Church numeral expression

```text
C = A (λr s. (r → s) → s → r)
```

is implemented exactly and is a closure on arbitrary concrete behaviors.
`Hereditary.closure_raw` proves the same for every simple arrow code over
one bound atom. `ChurchNumeral.raw_fixed_iff_top_or_finite_joins`
classifies its fixed points by observation coverage with finite joins of
partial Church trees, allowing joins inside successors. A nonbottom
infinite Church value is also fixed.

## Exact interpretation

`x ⊑ y` is observational order, `x ⊔ y` is binary join, and `⊥` and `⊤`
are bottom and top. Identity is `I x = x`; composition is
`(r ∘ s) x = r (s x)`. An admissible pair satisfies `r ∘ s ⊑ I`.
The arrow operation is `u → v = λf x. v (f (u x))` and associates right.
V is the corrected closure operator, so the target is `V C = C`.

`Hereditary.TypeCode` abbreviates the existing `ProbeType Unit`, a finite
simple arrow type with one atom α (Unit has just one atom label). Its pair
of positive and negative actions is

```text
(positive α, negative α) = (r,s)
positive (a → b) = negative a → positive b
negative (a → b) = positive a → negative b.
```

`Hereditary.action` reuses `probePair`. `action_admissible` proves the
lifted pair is admissible; `action_comp` proves the composition law with
the required reversed section order. `Hereditary.generator` compiles the
positive action to finite S/K/J syntax, where S implements substitution,
K constant functions, and J join. `generator_apply` is its exact denotation.
The prefix `Hereditary` means `Hstar.Hereditary`.

```text
Hereditary.raw type = A (Hereditary.generator type).
```

Every such raw cast is extensive (`raw_extensive`). For the simple type
`(α → α) → α → α`, the positive code is exactly the requested expression
with `r = a` and `s = a'`. `ChurchNumeral.transport_apply` checks

```text
positiveChurch r s f h x = r (f (s ∘ h ∘ r) (s x)).
```

The prefix `ChurchNumeral` means `Hstar.ChurchNumeral`. Its generator is
`ChurchNumeral.generator`, and its raw cast is `ChurchNumeral.raw`.

## Soundness for all hereditary arrow codes

`Hereditary.raw_fixes_typed` proves

```text
t : type  ⇒  Hereditary.raw type t = t
```

for every finite closed term t in the existing simply typed `LambdaKappa`
language. The typing predicate `LambdaKappa.HasType` permits application,
abstraction, constant functions, bottom, top, and joins at arbitrary nodes.
The equation concerns concrete observational denotations, and
`LambdaKappa.compile` supplies a finite S/K/J representative.

The logical relation relates atom values x,y when `x ⊑ s y` or `y = ⊤`;
arrows lift it by related arguments and results. Monotonicity of the one
shared section s preserves joins:

```text
x ⊑ s y and x' ⊑ s y'  ⇒  x ⊔ x' ⊑ s (y ⊔ y').
```

No join-preservation assumption on r or s is used. The fundamental lemma
relates every typed term to itself. Admissibility bounds its positive
action by the original term; the identity pair supplies the reverse bound.

## Church values and an explicit rejection

`ChurchNumeral.Tree` represents finite bodies

```text
body ::= x | h body | body ⊔ body | ⊥ | ⊤.
```

`Tree.compile` produces finite syntax for `λh x. body`.
`Tree.raw_fixes_compiled` fixes every such tree, including joins inside
successors. `raw_fixes_numeral` specializes this to every ordinary finite
Church numeral `λh x. hⁿ x`, where `hⁿ` means n repeated applications.

Define `successor n h x = h (n h x)` and `ω = Y successor`, where Y is the
verified operational least-fixed-point combinator. `omegaTerm` is its
finite implementation and `omega_denote` its exact denotation. Theorems
`omega_ne_bot`, `omega_unfold_apply`, and `raw_fixes_omega` establish

```text
ω ≠ ⊥
ω h x = h (ω h x)
C ω = ω.
```

Its finite bottom-based unfoldings are typed partial Church trees. Every
finite context observation of ω persists on one of those unfoldings, so
fixedness passes to the operational limit.

The ill-typed input `d = λh x. x x` is sent to top:
`raw_diagonal_top : C d = ⊤`. The proof uses the explicit admissible pair
`(push,pull)`, whose transported input is already top. This is one checked
rejection case, not completeness of rejection.

## Exact finite probes and raw closure

`Hereditary.raw_finite_eq_probe` gives one exact admissible pair attaining
the raw cast on each closed finite Böhm source, for any one-atom arrow
code. Its ranked probes check arity and forwarding through recursive
payload binders. Distinct markers identify variables and fresh marker
environments preserve their identity under nested abstractions.
`Hereditary.Forwarding.cancel` proves `r (s x) = x` for every behavior x.
The same pair handles all branches of a finite source.

Composing any additional transport with this attaining pair proves
`raw_finite_idempotent`. Finite observation approximation through both
casts gives `raw_isClosure` and `closure_raw` on arbitrary behaviors.
See [the paper proof audit](paper-progress.md#p3-and-p4--hereditary-closure-and-church-data-correctness)
for the dependency argument and exact scope.

## Church output density and fixed points

`ChurchNumeral.raw_finiteTree` constructs `finiteTree b` for every closed
finite Böhm tree b and proves its denotation equals the raw cast of b.
Finite eta comparison checks the forwarding of answer binders. Invalid
heads round to top, and valid iterator heads recursively repair their
payloads. A logical relation proves the upper bound, while one exact pair
attains the whole repair.

`ChurchNumeral.treeOutputCover` lifts this to arbitrary outputs. Every
successful observation has one finite partial Church tree below the output
retaining the same observation. Contexts may duplicate their input during
computation, and the witness serves all copies. `raw_fixed_iff_treeCover`
proves the converse too. `raw_fixed_iff_top_or_finite_joins` states P4 in
its finite-join form. Joins are also permitted inside successors, as
required by `internalJoin_counterexample`.

## Prenex binding

`Hereditary.prenexRawTerm` compiles one A callback per atom for
`ProbeType (Fin n)`. `prenexRaw_head_le_iff` quantifies over an
independent admissible assignment to all atoms.
`prenexRaw_fixes_typed` proves fixedness for every finite closed simply
typed term at those codes. `twoRaw_rejects_secondArgument` checks that
the two-atom cast at `α → β → α` sends `λx y. y` to TOP.
`prenexRaw_isClosure_of_attains` checks that finite attainment suffices,
using pointwise composition of assignments and
`TypeConstruction.isClosure_of_finite_attainment`.

**Closure.** `prenexRaw_isClosure` proves that the prenex cast is a closure
for every code over any finite number of atoms. The attaining assignment
is `Tagged.finiteAssign t b`. Atom `i` receives

```text
r_i = proj i ∘ retract       s_i = sectionMap ∘ inj i
inj i x = λk_0 ... k_(n-1). k_i x
proj i y = y h_0 ... h_(n-1),   h_i = I,  h_j = TOP for j ≠ i.
```

So `r_i (s_i x) = x` and `r_i (s_j x) = TOP` for `j ≠ i`
(`Tagged.assign_cancel`, `assign_reject`). The comparison
`prenexRaw_finite_eq_probe` follows the one-atom proof and carries the
expected result atom k. A typed head answers with its payload tagged by
its own result atom. Projection at k returns the payload when the atoms
agree and TOP otherwise (`Tagged.TagBound.of_rel`).

**Readback and coverage.** The tagged assignment is the composite of the
Scott tag pairs `(proj i, inj i)` with one constant ranked pair. So
`prenexRaw_finite_eq_tagUp` writes the cast of a finite Böhm tree as the
tag action applied to the one-atom cast at the erased type, which
`raw_finite_eq_repair` reads back as a typed eta-long form. `retagForm`
retypes that form at the original atoms. A head whose result atom differs
from the expected atom becomes TOP. `retagForm_typed` holds for every
input term, and `LongForm.retag_denote` gives the exact denotation on long
forms. Hence `prenexRaw_finite_eq_repair` identifies the finite cast with
the denotation of the typed term `prenexRepair t b`.
`prenexTypedOutputCover` lifts this to arbitrary outputs through the whole
observation, and `prenexRaw_fixed_iff_typedCover` classifies the fixed
points by finite typed observation covers.

Nested quantifiers, which bind atoms inside arrows, are outside this
prenex scope.

## General typed readback

For `t : Hereditary.TypeCode` and `b : Bohm 0`,
`Hereditary.repair_longForm` checks that `repair t b` is a typed
eta-long form. Its grammar allows bottom, top and joins at every type.
`Hereditary.raw_finite_eq_repair` identifies its denotation with
`app (raw t) (b.denote Fin.elim0)` in the concrete contextual quotient.

At a typed head the repair checks each actual argument at the head's
domain type. It eta-expands the residual head spine at the expected
type, using the reversed domain comparison for newly bound variables.
Extra binders at an atomic result must be forwarded in order. A failure
in an argument can produce TOP there while leaving the surrounding
application intact. At `((α → α) → α) → α`, `λh. h (λx z. x)`
casts to `λh. h TOP` by `Hereditary.higher_repair_rejects_argument`.

The source is below its repair, which is fixed by the cast. That gives
the upper bound. The same ranked pair used in `raw_finite_eq_probe`
gives the reverse bound for the whole tree. For arbitrary inputs,
`typedOutputCover_iff_finite` approximates the source through the whole
observation of the cast. `raw_fixed_iff_typedCover` then classifies
each fixed point by coverage with finite typed terms below it.

Review with:

```sh
lake build Hstar.Archive.HereditaryRepair Hstar.Hereditary.PrenexCoverage
lake env leanchecker --fresh Hstar.Archive.HereditaryRepair
lake env leanchecker --fresh Hstar.Hereditary.PrenexCoverage
```
