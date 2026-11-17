# Hereditary A closure and Church data correctness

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

## Two independently bound atoms

`Hereditary.twoRawTerm` compiles two nested A callbacks for
`ProbeType Bool`. `twoRaw_le_iff` quantifies over independent admissible
pairs at the two atoms. `twoRaw_fixes_typed` covers all finite typed
lambda-join terms at those codes, including nested lambdas.
`twoRaw_rejects_secondArgument` checks that the raw cast at
`α → β → α` sends `λx y. y` to TOP. The closure problem calls for
one attaining assignment with mutually rejecting cross sections.

## Stronger general typed-output coverage

`TypedCover a f` means every successful observation of f in a finite program
context persists on one finite typed term t of type a with `t ⊑ f`.
`raw_fixes_of_typedCover` fixes every value with this cover, and
`typedCover_fixed` preserves covers at operational limits with covered
finite unfoldings. Define

```text
TypedOutputCover a := ∀f. TypedCover a (Hereditary.raw a f).
```

`ChurchNumeral.typedOutputCover` proves the Church instance.
`ChurchNumeral.endo_typedOutputCover` uses the three outputs of SEMI at
`α → α`. For `(α → α) → α`, `ChurchNumeral.iterator_to_atom_typedOutputCover`
uses the Church cover of the cast of `λh x. f h`. Applying the resulting
typed witness to BOT at its base argument gives a single finite witness
below the smaller cast's output and preserves the successful context.
`Hereditary.raw_closure_of_outputCover` remains a useful sufficient-condition
theorem. The general typed-output coverage claim is still open as task
T3.4, while `Hereditary.closure_raw` proves closure independently.
At the next type `((α → α) → α) → α`, the identity candidate rounds
to TOP by `ChurchNumeral.higher_iterator_raw_identity_top`.
General coverage at that type remains open.

## Reproduction

```sh
lake build Hstar.HereditaryClosure Hstar.ChurchTreeRepair Hstar.ChurchTypeCoverage
lake build
lake test
lake env leanchecker Hstar.HereditaryProbes Hstar.HereditaryProbeStacks \
  Hstar.HereditaryProbeFrames Hstar.HereditaryForwarding \
  Hstar.HereditaryTypedSpines Hstar.HereditaryHeadComparison \
  Hstar.HereditaryClosure Hstar.ChurchTreeRepair
lake env leanchecker --fresh Hstar
lake env lean --stdin <<'LEAN'
import Hstar
#print axioms Hstar.Hereditary.Forwarding.cancel
#print axioms Hstar.Hereditary.raw_finite_eq_probe
#print axioms Hstar.Hereditary.closure_raw
#print axioms Hstar.ChurchNumeral.raw_finiteTree
#print axioms Hstar.ChurchNumeral.raw_fixed_iff_top_or_finite_joins
LEAN
```

The full build, `lake test`, ordinary replay of all eight new modules,
and fresh replay of `Hstar` passed. The axiom audits use only Lean's
standard `propext`, `Classical.choice`, and `Quot.sound`, or subsets of
these. Replay uses Lean's kernel. The headline tests pin the unconditional
P3 and P4 statements and their axiom dependencies.
