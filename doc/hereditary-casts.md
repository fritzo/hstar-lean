# Hereditary A casts and the Church closure conjecture

The raw Church numeral expression

```text
C = A (λr s. (r → s) → s → r)
```

is implemented exactly and has checked fixed-point soundness for every
finite Church tree and a nonbottom infinite Church value. More generally,
the raw A interpretation of every hereditary arrow code over one bound atom
fixes every finite simply typed lambda-join term of that type.

**Closure of C on arbitrary inputs remains a conjecture.** No outer V is
inserted. A named typed-output coverage premise is sufficient for closure;
that premise has not been proved for the Church code or general hereditary
codes. Soundness alone is not the missing coverage theorem.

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

## The remaining output-density obligation

`TypedCover a f` means every successful observation of f in a finite program
context persists on one finite typed term t of type a with `t ⊑ f`.
A context is a program with a hole; it may duplicate its input during
computation. One t must retain the whole observation and all duplicated uses.

`raw_fixes_of_typedCover` fixes every value with this cover. The theorem
`typedCover_fixed` preserves covers at operational limits with covered
finite unfoldings. The named, currently open premise is

```text
TypedOutputCover a := ∀f. TypedCover a (Hereditary.raw a f).
```

`raw_closure_of_outputCover` proves `V (Hereditary.raw a) = Hereditary.raw a`
under this explicit hypothesis. The Church-specific target now reduces to `ChurchNumeral.TreeOutputCover`
on closed finite Böhm sources. Exact diagonal rejection and repair of
finite applicative bodies are checked. The remaining case includes
locally bound variables and balanced heads with incorrect forwarding.
See [the paper proof audit](paper-progress.md#p3-and-p4--hereditary-closure-and-church-data-correctness)
for the reduction and the checked arity-pair counterexample.

The composition law alone does not close this gap: a retraction applied to
a raw output can inspect joined branches together. Arbitrary retractions
need not preserve binary joins. The polynomial theorem resolves this by
finite constructor rounding; the hereditary case still needs a corresponding
typed observation argument. The dissertation's original Simple definition
contains V explicitly and does not prove this raw closure conjecture.

## Reproduction

```sh
lake build Hstar.ChurchNumeralCast
lake build
lake env leanchecker Hstar.ChurchNumeralCast
lake env leanchecker --fresh Hstar.ChurchNumeralCast
lake env lean --stdin <<'LEAN'
import Hstar.ChurchNumeralCast
#print axioms Hstar.Hereditary.raw_fixes_typed
#print axioms Hstar.Hereditary.raw_closure_of_outputCover
#print axioms Hstar.ChurchNumeral.Tree.raw_fixes_compiled
#print axioms Hstar.ChurchNumeral.raw_fixes_omega
#print axioms Hstar.ChurchNumeral.raw_diagonal_top
LEAN
```

Replay uses Lean's kernel, not an implementation-independent verifier.
The axiom audits use only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`. The output-cover premise is an explicit theorem hypothesis.

Verification at this checkpoint: the full build passed (926 jobs), as did
ordinary and fresh replay of `Hstar.ChurchNumeralCast`, including all three
new modules. The listed axiom audits and local documentation-link checks
passed. Warnings remain errors, and no placeholder proofs or calculus axioms
were introduced.
