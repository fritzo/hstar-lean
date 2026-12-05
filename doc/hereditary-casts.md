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

**Join preservation.** `prenexRaw_preservesJoin` and `raw_preservesJoin`
prove that prenex and one-atom casts preserve binary joins.
`isClosure_preservesJoin_of_finite_fixed` gives closure and join
preservation from a join-closed class of fixed points that contains every
finite output. Typed terms form such a class, since a join of typed terms
is typed. The proof approximates both arguments by finite trees through
one observing context.

The [pair quantification development](system-f.md#pair-quantification-under-arrows)
proves closure for a class of types with quantifiers inside arrows.
Typed readback here concerns prenex types.

## Codes with payload atoms

`Hereditary.codeRaw` casts a simple type over `Option (Fin n)`. The atom
`none` is the payload type `any`. Its pair is the identity pair and A does
not bind it. The atoms `some i` are bound independently, as in
`prenexRaw`. `codeRaw_head_le_iff` quantifies over admissible
assignments to the bound atoms.

**Typed fixedness.** `CodeTyped` extends simple typing with one rule: a
term whose denotation does not depend on its environment may stand at
type `any`. `codeRaw_fixes_typed` proves that every finite closed
code-typed term is fixed. No polarity condition is needed.

**Instances.** `codeRaw_ofPrenex` and `codeRaw_ofHereditary` identify the
prenex and one-atom casts with codes that have no payload atom.
`polyCast` implements the polynomial cast interface at
`polyCode m arity`, whose handler `i` has type `any -> ... -> any -> a`
with `arity i` payload slots. Hence `codeRaw_polyCode` equals
`Polynomial.raw arity`, and closure and join preservation transfer.
`codeRaw_anyArrow_apply` shows that a leading payload argument passes
through: the cast at `any -> t` is the cast at `t` after application.
So `codeRaw_anyArrow_isClosure` holds although this `any` is negative.

**Criteria.** `codeRaw_of_readback` derives closure, join preservation,
typed output coverage and the classification of fixed points from a
finite code-typed readback (`CodeReadback`).
`codeRaw_isClosure_of_density` derives closure from density attainment.
For each finite source it asks for a behavior `F` of a pair, with
`codeRaw t b ≤ F (BOT, TOP)` and `F (q.1, q.2)` below an admissible
instance at every exact generated pair `q`. `le_of_exact_pairs` is the
pair form of exact-section density. A constant `F` is finite attainment.

**Single assignments fail.** `boox_not_attained` proves that no admissible
assignment attains the cast at `(any -> a) -> a` on `λh. h h`. The cast
applied to `I` is TOP (`boox_selfApply_identity`), by exact-section
density. One pair `(r, s)` gives `r (s s) ≤ s`, which forces `s = TOP`
and then `r TOP = BOT`. So `prenexRaw_isClosure_of_attains` cannot be
extended to payload codes, and closure needs density.

**Positive payload codes.** For every code whose payload atom `any`
occurs only positively, over any number of bound atoms,
`codeRaw_finite_eq_repair` proves exact finite readback:
`codeRaw t b = codeRepair t b` on every finite Böhm tree `b`.
`codeReadback` then feeds `codeRaw_of_readback`, which gives closure
(`codeRaw_isClosure`), preservation of binary joins
(`codeRaw_preservesJoin`), typed output coverage (`codeRaw_typedCover`)
and the classification of fixed points by code-typed covers
(`codeRaw_fixed_iff`). Church lists `(any -> a -> a) -> a -> a` are an
instance (`listCode_isClosure`). `listCode_nestedMisuse` checks that
`λc n. c (λk. k) (λz. n)` casts to `λc n. c (λk. k) TOP`: the nested
misuse is raised while the closed payload is kept.

The readback `codeRepair` (module `Hstar.Hereditary.CodeRepair`) follows
the one-atom repair, with two extra variables in the output context.
Variable `P` fills payloads and variable `M` fills detected misuse.

* At an `any` position the source subtree is kept. Each of its free
  variables is replaced by `fun z1 ... zk => P BOT`, where `k` is the
  arity of the variable's type plus a padding `N`.
* A head at a type ending in `any` is eta-expanded. Its value lands in a
  payload and is filled through `P`.
* Misuse at a type whose result atom is `any` is not observed by any
  retraction, because the pair at `any` is the identity. It is filled
  through `P` as well, never through `M`.

With `P = M = TOP` the readback is code-typed (`CForm.subst`) and lies
above the source (`crepair_upper`). This gives the upper bound by typed
fixedness. `Observation.Behavior.app_top_top` (module `Hstar.TopSplit`)
proves `f TOP TOP = f TOP BOT ⊔ f BOT TOP`. So the lower bound splits into
two halves:

* Misuse at TOP, payloads at BOT (`CodeMisuse.crepair_lower`). This is a
  port of `repairTree_lower`. The tagged ranked probe of
  `PrenexClosure` keeps the identity at `any`. A payload lies above its
  BOT-filled copy in every environment, so the payloads do not interfere
  with the comparison.
* Payloads at TOP, misuse at BOT (`CodePayload.crepair_payload_lower`).
  Every bound atom receives one exact pair `q` composed with `N` TOP
  feedings. Forwarding-only binders receive TOP, and surplus or
  eta-forwarded arguments are absorbed by the constant binders of the
  section. Exact-section density then raises `q.2` to TOP.

Single assignments still fail (`boox_not_attained`). The join of the two
halves is what attains the cast.

**Generators.** Module `Hstar.Hereditary.CodeGenerators` states the
result for A applied to a behavior, without naming a code. The relation
`IsCode pol g h` on binary behaviors is generated by three rules. The
projections `fun r s => r` and `fun r s => s` are related at both
polarities. The constants `fun r s => I` are related at positive
polarity only. If `IsCode (!pol) g1 h1` and `IsCode pol g2 h2`, then
`IsCode pol` relates `fun r s => h1 r s -> g2 r s` and
`fun r s => g1 r s -> h2 r s`. `IsCode.exists_code` finds a code with
`any` at polarity `pol` whose retract and section are `g` and `h`.
`aConstructor_eq_codeRaw` identifies `A g` with that code cast. So
`IsCode.isClosure`, `IsCode.preservesJoin` and `IsCode.fixed_iff` hold
for every positive generator. These are the generic `PCODE`/`NCODE`
rules proposed for pomagma's `a.theory`. The relation covers one bound
variable; nested binders for several variables are not stated.
`IsCodeGen g h` drops the polarity: `any` is allowed at either polarity,
and `IsCodeGen.isClosure` and `IsCodeGen.preservesJoin` follow from
`codeRaw_isClosure_all`. The polarity is still needed for the description
of fixed points (`IsCode.fixed_iff`).

**Negative payloads.** Module `Hstar.Hereditary.CodeNegative` collects
the first facts. Every admissible retraction lies below DIV
(`retract_le_div`), and `(DIV, BOT)` is admissible. So at a code whose bound
atoms occur only positively the cast is the instance at `(DIV, BOT)`
(`codeRaw_eq_div_instance`); the cast at a bare atom is DIV
(`codeRaw_var`). A value of type `any` from the context can be tested for
convergence: `fun h => h TOP` at `(a -> any) -> a` casts to
`fun h => DIV (h TOP)`, and `fun h y => h y` at `(a -> any) -> a -> a`
casts to `fun h y => DIV (h y)`. It can also hand the term's data back:
`fun h y => h y y` at `h = K I` casts to `y`
(`codeRaw_mixCode_applyArgTwice_ki`). The instance there is
`r (h (r (s y)) (s y))`, so the value of type `any` is retracted at the
type `a -> a` of its use. A readback that fills arguments handed to such a
value with TOP and tests the result for convergence is therefore wrong.
Module `Hstar.Hereditary.CodeNegativeFixed` proves the general form of
this example: for every `h`, the cast of `fun h y => h y y` is
`fun h y => C (h y) y`, where `C` is the cast at `a -> a`
(`codeRaw_mixCode_applyArgTwice`). For the nested use
`fun h y => h (h y y) y`, the cast is `fun h y => C (h (C (h y) y)) y`
(`codeRaw_mixCode_nested`). The upper bound is `codeRaw_mixCode_nested_le`.
The lower bound needs one pair that attains both casts at once. It
approximates `h y` and the outer argument by finite sources `b1` and
`b2`. The tagged pair `Tagged.boundedAssign t W` is exact and attains the
prenex cast on every finite source of weight at most `W`
(`prenexRaw_bounded_eq_probe`), so it serves both sources when `W` is at
least the sum of their weights.

The fixed points at a negative payload are not the typed covers.
`CodeTyped.indep` is a logical relation that ignores values of type
`any`; with it, a code-typed term at `(a -> any) -> a` does not depend on
its argument. The cast output `fun h => DIV (h TOP)` is fixed, but every
code-typed term below it is BOT at `h = I`
(`negAnyCode_fixed_not_typedCover`).

**Every code.** Module `Hstar.Hereditary.CodeUniversal` proves closure and
join preservation for every code, with any number of bound atoms and
`any` at either polarity (`codeRaw_isClosure_all`,
`codeRaw_preservesJoin_all`). No readback is used. The generic ABIND
theorems `GenericABind.dominance` and
`GenericABind.callback_planned_approximation` turn every observation of an
admissible A instance into one at `(retraction n tests, sec n)`, whose
retraction preserves binary joins. So upper bounds for A and for every code
cast need only be checked at such pairs (`aConstructor_le_of_joinPairs`,
`codeRaw_le_of_joinPairs`). There the instance of a code preserves joins
(`probePair_preservesJoin`): the argument occurs once, under the
retraction of the result atom or the identity at `any`. Every trace of a
cast is a trace of one admissible instance (`codeRaw_trace`), and
instances compose. `PreservesJoin.app_le_of_trace_cover` then bounds an
instance of the cast by the cast, which is idempotence. Binary join
preservation follows in the same way. Every admissible retraction is
strict, since `r BOT <= r (s BOT) <= BOT`, so every instance and hence the
cast is strict (`codeRaw_bot`). The cast therefore preserves all finite
joins, including the empty one.

**Generators that are not codes.** The same argument applies to any A
generator (module `Hstar.Hereditary.GeneratorClosure`). A at `g` is a
closure when some admissible instance lies above I, and the instances at
admissible pairs whose retraction preserves joins themselves preserve
binary joins and absorb mixed composites (`isClosure_aBind_of_joinPairs`).
The older criterion `isClosure_aBind_of_mixed_absorption` asks for join
preservation at every admissible pair. Join preservation and strictness of
A follow from the same premises at join-preserving pairs
(`aBind_preservesJoin_of_joinPairs`, `aBind_bot_of_joinPairs`). For
example, boxes whose payload is cast by a closure `c`, with generator
`fun r s => (c -> s) -> r`, give a closure that preserves finite joins
(`boxOf_isClosure`, `boxOf_preservesJoin`, `boxOf_bot`). At `c = I` this is
BOOX. For other closures `c` the generator is not a code, and its instances
preserve joins only when the retraction does.

**Functorial generators.** Module `Hstar.Hereditary.FunctorialClosure`
states the criterion as unary relations on generators, suitable for Horn
rules. Pairs compose by `(r, s) (t, u) = (r o t, u o s)`. `Fun true g` and
`Fun false g` are covariant and contravariant functors on pairs, generated
by `fun r s => r`, `fun r s => s`, constant closures at either variance,
and arrows, which exchange the variance of their domain. Every such
functor is extensive at the identity pair and satisfies its functor law
(`Fun.extensive`, `Fun.functorial`). `CastGen g` restricts the result
chain: `fun r s => r`, a constant closure that is strict and preserves
joins, or an arrow from any `Fun false` domain to a `CastGen` codomain. A
at every `CastGen` generator is a closure that preserves finite joins
(`CastGen.isClosure`, `CastGen.preservesJoin`, `CastGen.bot`). Code
generators are cast generators (`IsCodeGen.castGen`), and so are boxes
whose payload is cast by any closure (`boxOf_castGen`): closures in
payload positions need not preserve joins.

**Code combinators.** Module `Hstar.Hereditary.CodeCombinators` writes
one-variable codes with three constants. A code term maps the pair `<r, s>`
to the pair `<tau+, tau->`: `VAR = I`, `ANY = K <I, I>`, and
`ARR a b = fun p => <snd (a p) -> fst (b p), fst (a p) -> snd (b p)>`.
The generator of a code term `c` is `codeGen c = fun r s => fst (c <r, s>)`.
`codeTerm_apply` computes every code term on a pair, and
`aConstructor_codeGen` identifies A at its generator with the code cast.
The grammar `c ::= VAR | ANY | ARR c c` is `IsCodeTerm`; A at the
generator of each of its terms is a closure that preserves finite joins
(`IsCodeTerm.isClosure`, `IsCodeTerm.preservesJoin`, `IsCodeTerm.bot`).
So a context-free grammar over three constants samples the one-variable
codes, with `any` at either polarity.

**Applying fixed points.** Module `Hstar.Hereditary.CodeApplication`
proves that covers by code-typed terms are closed under application, for
every code (`CodeTypedCover.app`). Covers are fixed by the cast
(`codeRaw_fixes_of_typedCover`), so when the fixed points at `a -> b` and
at `a` are the covers, applying a fixed point at `a -> b` to a fixed point
at `a` gives a fixed point at `b` (`codeRaw_fixed_app`). That holds when
`a -> b` and `a` are both positive, that is, when `a` has no `any`
and `b` is positive.
`codeRaw_app_fixed` states the same for cast outputs. When `a` contains
`any`, its fixed points need not be covers
(`negAnyCode_fixed_not_typedCover`). A direct proof
would need `x <= s_a x` for fixed `x` and admissible sections, which fails
for concrete exact pairs. Using one generic pair per bound variable
supplies the contextual inequality for every code.

Module `Hstar.Hereditary.CodeNegativeApplication` proves the rule in two
cases with `any` in the domain. At codes whose bound atoms occur only
positively the cast is its instance at `(DIV, BOT)`, so the fixed points
are the outputs of that instance (`codeRaw_fixed_iff_div`), and a fixed
point at `a -> b` sends every argument to a fixed point at `b`
(`codeRaw_app_fixed_of_boundAt`, `negAnyCode_app_fixed`). Separately, the
rule holds for any argument that every admissible section moves up
(`codeRaw_app_fixed_of_section_le`). Fixed points at `a -> any` are
constant functions and qualify (`varAny_fixed_section_le`), so the rule
holds at `(a -> any) -> a -> a` (`mixCode_app_fixed`).

**Self-related fixed points.** Module `Hstar.Hereditary.CodeSelfRelated`
reduces the rule to one question per code. A value is self-related at `t`
when the logical relation `RelWith` relates it to itself for every choice
of sections at the bound atoms, with I at `any` (`SelfRel`). Self-related
values are fixed (`SelfRel.fixed`) and closed under application
(`SelfRel.app`). Fixed points are self-related at positive codes, since
the relation passes from typed terms to the values they cover
(`selfRel_of_typedCover`), and at codes whose bound atoms are positive,
since the instance at `(DIV, BOT)` is self-related (`selfRel_of_boundAt`).
So the rule holds whenever `a -> b` and `a` are each in one of these
families (`codeRaw_fixed_app_of_selfRel`), for example at
`((a -> any) -> a) -> a -> a` (`negAnyArg_app_fixed`), whose domain has a
fixed point that the section at `(DIV, BOT)` sends to BOT. For every code,
fixed points are related to themselves at the sections of Galois
connections, where the relation is the graph of the retraction
(`rel_galois_iff`, `rel_of_fixed_galois`); so every Galois instance of the
cast at `b` sends `f x` below `f x` (`codeRaw_app_galois_le`). Whether
every fixed point is self-related is open.

**Application at every code.** Module
`Hstar.Hereditary.CodeGenericApplication` proves the rule for every finite
number of independently bound atoms, with `any` at either polarity
(`codeRaw_fixed_app_all`). Give each bound atom a distinct generic pair.
The inequality `I <= s ∘ r` holds in contextual order for each pair
(`GenericABind.contextual_identity_le_unit`) and lifts through arrows
(`GenericCast.unit_le`). The generic section at the domain moves each
fixed point up (`GenericCast.le_section`), and the generic retraction at
`b` sends `f x` below `f x` (`GenericCast.retract_app_le`). Since `f x`
has no live names, the bound holds under every admissible assignment to
the pairs (`GenericABind.Less.semanticLess_of_nameBound_zero`). The head
rule `codeRaw_head_le_iff` gives the result at the simultaneous cast.
These codes quantify at the outermost level, with arrows between bound
atoms and `any` in the body.

**Inhabitants of casts with closure literals.** Module
`Hstar.Hereditary.CastInhabitants` adds closure literals to one-variable
types (`CastType`: the atom, `lit c` for a closure `c`, and arrows). At a
pair `(r, s)` a literal has retraction and section `(c, c)`
(`CastType.pairAt`). The combinator term of a type uses
`LIT c = K <c, c>` beside `VAR` and `ARR` (`castTerm`, `castTerm_apply`).
Its generator is always a covariant `Fun` (`castTerm_fun`), and a
`CastGen` when the positive literals on the result spine are strict and
preserve joins (`castTerm_castGen`). Typed fixedness needs a logical
relation that depends on polarity: at a positive literal `x` is related to
`y` when `c x <= y`, at a negative literal when `x <= c y`. The typing
judgment `CastType.Typed` tracks polarity: arguments and bound variables
take the opposite polarity, types without literals change polarity freely,
and bottom and joins are typed where the positive result literals are
strict and preserve joins. A term typed at a positive type, with free
variables bound to self-related values, is fixed by A at the generator
(`CastType.fixes_typed`, `castTerm_fixes_typed`). A variable at a positive
literal `c` may be bound to any fixed point of `c`, and at a negative
literal to anything. For example `c v = v` gives
`A (boxOfGen c) (C I v) = C I v` (`boxOf_fixes`).

**Moving closure literals out of a cast.** Module
`Hstar.Hereditary.CastPayloadMaps` shows that A at the generator of a cast
type is the code cast of its erasure after a payload map. A cast type acts
functorially on two independent pairs, the atom's pair and each literal's
`(c, c)`, so every instance factors as
`ret t (r, s) = ret (erase t) (r, s) o ret t (I, I)`
(`CastType.pairAt_factor`), where `erase t` replaces every literal by `I`.
When every instance of `g` ends with the same map `M`,
`A g = A h o M` (`aConstructor_comp_right`). Hence
`A (gen t) = codeRaw (erase t) o ret t (I, I)` (`aConstructor_castTerm`).
For boxes, `A (boxOfGen c) = A (boxOfGen I) o ((c -> I) -> I)`
(`boxOf_payloadMap`): the payload is cast by `c` on the way in, and the
rest is the code cast.

**Application with arbitrary closure literals.** The theorem
`IsLiteralCode.app_fixed` uses one unary certificate on a source term built
from the bound variable, closure literals, and arrows. No strictness
hypothesis on the literals is needed. The fixed points of the raw cast
are exactly the common fixed points of the erased code cast and the
literal map (`fixed_literalCast_iff`), since both maps are extensive.
At an arrow the literal map is the ordinary arrow between the literal
maps of the domain and codomain. The two application rules combine to
give fixedness at the result. Taking the least closure of the raw cast
preserves these fixed points (`IsLiteralCode.closure_fixed_iff`).

**Several bound atoms.** Module `Hstar.Hereditary.NestedClosure` binds a
generator `g r1 s1 ... rn sn` by nested A:
`nestA (n + 1) g = A (fun r s => nestA n (g r s))` (`nestA_succ_apply`,
`nestA_one`). Nested A is the join of the instances `instN n g rho` over
admissible assignments (`nestA_head_le_iff`, `nestA_head_trace_iff`),
bounds need only be checked where every retraction preserves joins
(`nestA_le_of_joinPairs`), and at codes it is the simultaneous code cast
(`nestA_eq_codeRaw`). The closure criterion carries over
(`isClosure_nestA_of_joinPairs`), as do the unary relations: `FunN n` and
`CastGenN n` index `ret` and `sec` by an atom, and assignments compose
pointwise. Nested A at every `CastGenN n` generator is a closure that
preserves finite joins (`CastGenN.isClosure`, `CastGenN.preservesJoin`,
`CastGenN.bot`), and `CastGen` is `CastGenN 1` (`CastGen.castGenN`).

**Recursive casts without V.** Module `Hstar.Hereditary.CastRecursion`
replaces V in recursive closures by a join with I. When `F` sends closures
to closures, `closedFixedPoint F = Y (V o F)` equals
`Y (fun t => I | F t)` (`closedFixedPoint_eq_fixed_seedStep`): both least
fixed points are the join of their iterates from I, and from I both steps
compute the chain `F^n I` of closures. So `Y (fun t => I | F t)` is a
closure and unfolds by `F` (`fixed_seedStep_isClosure`,
`fixed_seedStep_unfold`). The seed matters: `Y I = BOT`. Steps given by A
at cast generators preserve closures with the recursive variable at any
polarity (`castGen_recursion`, `castGenN_recursion`); for example
`mu X. BOX_OF X = Y (fun t => I | A (boxOfGen t))` (`boxOf_recursion`).

**Naturality.** For `e` fixed at `c -> d`, the application rule gives
`CAST d (e x) <= e (CAST c x)` (`IsCodeTerm.codeCast_app_le` in
`Hstar.Pomagma.Codes`). The reverse inequality fails, even at `a -> a`,
for a closed typed `e` that is strict and preserves TOP
(`codeCast_naturality_counterexample`). With `e = fun f y => f BOT` and
`x = CI TOP`, SEMI raises `x` to TOP, so `e (SEMI x) = TOP`, while
`e x = BOT`. The cast tests `x` on inputs that `e` never supplies. So the
erasure laws `E (T x) = SEMI (E x)` are not instances of a general
naturality law; they use the shape of the erasure context.

That shape suffices. In `Hstar.Pomagma.CodeErasure`, a head context
`E y z = y (u1 z) ... (uk z)` commutes with A whenever it commutes with
every admissible instance (`aConstructor_headContext`), because both sides
are bounded through the head law of A. For codes the instance equation
holds when each `u_i` is a natural handler: the section of its handler
code at `(r, s)` sends `u_i z` to `u_i (s z)` (`IsHandler`). This holds for
`I` at `a`, `K w` at `any`, and `K o u` at `c -> h` for every code `c`
when it holds for `u` at `h`. So
`(CAST (h -> b) x) o u = CAST (a -> b) (x o u)` and its two-handler form
`IsHandler.erase_two` hold for every result code `b`, and with `b = a`
they give all five erasure laws of `types.theory`. The counterexample's
`BOT` argument is not natural, since a section need not be strict.

Rejection follows as for polynomials (`Hstar.Pomagma.CodeRejection`).
SEMI raises every input not below I, and a strict natural handler
reflects TOP by evaluation at BOT, so `E x <= I` or `CAST c x = TOP`.
Handlers that also preserve TOP reflect BOT, giving the trichotomy TOP,
BOT, or `E (CAST c x) = I`. When each handler `u` has a lower adjoint `d`
(`d o u <= I <= u o d`), `E x <= I` is equivalent to `x` lying below the
envelope `fun y1 ... yk => d1 y1 | ... | dk yk`. The identity is its own
adjoint and `(K o u, d o CI TOP)` is an adjoint pair when `(u, d)` is, so
constant handlers have envelopes that apply each handler to TOP payloads.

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
