# Conjunction contexts exist exactly for uniformly killable classes

This note states a conjecture motivated by conflict-driven search over
lambda-join programs (`pomagma-private/doc/nn_sat_design.md`, section
"Certificates and splitting"). It asks when one term can compute the
conjunction of two convergence tests, and whether type casts such as SEMI are
needed to make that possible.

**Status: conjectured, with a complete informal proof sketch.** Both
directions reduce to existing checked lemmas, listed below. Nothing here is
checked in Lean yet. The proposed module is `Hstar/ConjunctionSplitting.lean`.

## Motivation

A search engine wants to split a problem into conjuncts: two closed subterms
whose convergence together decides the whole. Within the calculus that needs a
context `C` with

```text
C[s₁, s₂] converges  iff  s₁ converges and s₂ converges.
```

The engine's designers want to know whether such contexts exist on all untyped
terms, or whether a cast such as SEMI is unavoidable. The answer proposed here
is neither. No context works on all terms, and casts do not help, because every
cast's range contains TOP. What makes splitting possible is a uniform bound on
how many arguments a convergent input can absorb before reaching its head
variable.

`Bohm.robustArgs_iff_of_strict` (`doc/robust-strict-contexts.md`)
characterizes contexts whose convergence follows from one subterm's
convergence. `HeadExpr.bot_of_strict_each` (`Hstar/JointStrictness.lean`)
shows that uniform strictness in two independent holes over *all* behaviors is
degenerate. This note asks the class-relative question between the two: for
which input classes does a conjunction context exist?

## Setting

Work in `Observation.Behavior`, the concrete quotient of finite SKJ code by
contextual observation equality. BOT, written `⊥`, is divergence. TOP, written
`⊤`, is the greatest behavior. Application is `app`, written by juxtaposition,
and `applyList f xs` applies `f` to the list `xs` from left to right. A
behavior *converges* iff it is not `⊥`. A two-hole context is represented by
the closed behavior `c = λv₁ v₂. C[v₁, v₂]`; holes are filled by closed
behaviors, so no capture arises. Every behavior is definable, being a quotient
of finite code.

`DIV` is `Observation.Behavior.div`, the closure of `K`. It maps `⊥` to `⊥`
and every other behavior to `⊤` (`div_bot`, `div_eq_top_of_ne_bot`).

## Definitions

**Splits.** A behavior `c` splits classes `X₁, X₂ ⊆ Behavior` if

```text
for all s₁ ∈ X₁ and s₂ ∈ X₂:   c s₁ s₂ ≠ ⊥  ↔  s₁ ≠ ⊥ ∧ s₂ ≠ ⊥.
```

**Uniformly killable.** A class `X` is uniformly killable if

```text
there is n such that s ⊥ⁿ = ⊥ for every s ∈ X.
```

Here `⊥ⁿ` is `n` BOT arguments. Divergent members satisfy this for every `n`,
so the condition constrains only the convergent members. Informally, every
convergent member is a join of head normal forms `λa₁…aⱼ. aᵢ P̄` with `i ≤ n`.
The head variable is reached within `n` arguments. TOP is never killed, since
`⊤ ⊥ⁿ = ⊤`.

## Conjecture

```text
If ⊥ ∈ X₁ and ⊥ ∈ X₂, then some c splits X₁, X₂
iff X₁ or X₂ is uniformly killable.
```

When `X₂` is killable at `n`, an explicit splitting context is

```text
c = λs₁ s₂. s₂ (DIV s₁) … (DIV s₁)        (n copies of DIV s₁)
```

and `X₁` is unrestricted; it may contain `⊤`. The case where `X₁` is killable
is symmetric. A finite closed term suffices; no recursion is needed.

**Corollary (no universal conjunction).** No behavior splits a class
containing `⊥` together with `⊤` or with every last projection
`πₘ = λx₁…xₘ. xₘ`, since `πₘ ⊥ⁿ ≠ ⊥` for `m > n`. In particular no context
splits all finite TOP-free closed terms. The design document states this
corollary as a proposition and leaves the characterization as a conjecture.

## Proposed Lean statement

```lean
namespace Hstar.Observation.Behavior

def Splits (c : Behavior) (X₁ X₂ : Set Behavior) : Prop :=
  ∀ s₁ ∈ X₁, ∀ s₂ ∈ X₂,
    app (app c s₁) s₂ ≠ ⊥ ↔ s₁ ≠ ⊥ ∧ s₂ ≠ ⊥

def UniformlyKillable (X : Set Behavior) : Prop :=
  ∃ n, ∀ s ∈ X, applyList s (List.replicate n ⊥) = ⊥

theorem exists_splits_iff (X₁ X₂ : Set Behavior)
    (h₁ : ⊥ ∈ X₁) (h₂ : ⊥ ∈ X₂) :
    (∃ c, Splits c X₁ X₂) ↔ UniformlyKillable X₁ ∨ UniformlyKillable X₂
```

The hypotheses `⊥ ∈ Xₖ` are necessary. Without them, `X₁ = X₂ = {⊤}` is split
by `c = ⊤` although neither class is killable. No convergent-member hypothesis
is needed, because a class whose members all diverge is killable with `n = 0`.

## Proof sketch

### Sufficiency

Let `X₂` be killable at `n`, and let `c` satisfy
`app (app c s₁) s₂ = applyList s₂ (List.replicate n (app div s₁))`. Such a `c`
is definable from finite code.
- `s₂ = ⊥`: `applyList_bot`.
- `s₁ = ⊥`: `div_bot` makes every argument `⊥`, and killability gives `⊥`.
- `s₁ ≠ ⊥`: `div_eq_top_of_ne_bot` makes every argument `⊤`, and
  `Behavior.applyList_top_eq_bot_iff` (`Hstar/GenericHeadTests.lean`) gives
  `applyList s₂ (List.replicate n ⊤) = ⊥ ↔ s₂ = ⊥`.

The first two cases give `⊥` exactly when the right side is false, and the
third gives the equivalence directly. Membership `s₁ ∈ X₁` is never used.

### Necessity

Suppose `c` splits `X₁, X₂`, both containing `⊥`. If either class has no
convergent member, it is killable with `n = 0`. Otherwise pick convergent
`s₁ ∈ X₁` and `s₂ ∈ X₂`. Then `c s₁ s₂ ≠ ⊥`, so `c ≠ ⊥`, and

```text
c ⊥ ⊥ = ⊥,    c s ⊥ = ⊥ for s ∈ X₁,    c ⊥ s = ⊥ for s ∈ X₂.
```

Apply `Observation.converges_head_bound` (`Hstar/HeadExposure.lean`) to a code
representative of `c`, as in `Behavior.exists_headPosition`
(`Hstar/RobustHead.lean`). It yields `n` and one of two uniform lower bounds
over every environment `env : Fin (n + 1) → Behavior` of symbolic arguments.

- **TOP case,** `⊤ ≤ applyList c (List.ofFn env)`. Take the first two entries
  `⊥` and the rest `⊤`. The right side is `applyList (c ⊥ ⊥) rest = ⊥`,
  which contradicts `⊤ ≤ ⊥`. If `n = 0`, use `app ⊤ ⊥ = ⊤ ≤ c ⊥ ⊥` instead.
- **Head case,** `applyList (env i) (List.replicate k ⊥) ≤
  applyList c (List.ofFn env)`.
  - `i ≥ 2`, a probe: put `⊤` at `i`, `⊥` in both holes, and `⊤` elsewhere.
    Then `⊤ ≤ ⊥`, a contradiction.
  - `i = 0`, the first hole: put `s ∈ X₁` there, `⊥` in the second, and `⊤`
    elsewhere. Then `s ⊥ᵏ ≤ applyList (c s ⊥) rest = ⊥`, so `X₁` is
    killable at `k`. If `n = 0`, the bound is `s ⊥ᵏ ≤ c s`. Applying both
    sides to `⊥` with `app_mono` gives `s ⊥ᵏ⁺¹ ≤ c s ⊥ = ⊥`, so `X₁` is
    killable at `k + 1`.
  - `i = 1`, the second hole: symmetric, so `X₂` is killable.

`converges_head_bound` already accounts for joins and for arbitrary
head arguments, which are bounded below by `⊥ᵏ` through monotonicity. So the
argument needs no normalization, linearity, or join-freeness assumption on `c`.
It follows `HeadExpr.bot_of_all_killed` closely. That theorem tests the
vectors `(⊥, ⊤)` and `(⊤, ⊥)`; this one tests `(s, ⊥)` and `(⊥, s)`
for class members `s`, which is what turns a contradiction into a bound.

## Examples

| Class `X` (each contains `⊥`) | Killable? | Splitting context for `X, X` |
|---|---|---|
| `{⊥, I}` | at 1 | `s₂ (DIV s₁)`, or simply `s₁ s₂` |
| `{⊥, I, ⊤}`, the range of SEMI | no: `⊤ ⊥ⁿ = ⊤` | none |
| `{⊥, K, F}` with `F = λx y. y` | at 2 | `s₂ (DIV s₁) (DIV s₁)` |
| range of BOOL, which contains `⊤` | no | none |
| boxes `{⊥} ∪ {λf. f x}` | at 1 | `s₂ (DIV s₁)` |
| Church numerals `{⊥} ∪ {λf x. fᵐ x}` | at 2 | `s₂ (DIV s₁) (DIV s₁)` |
| `{⊥} ∪ {πₘ : m ≥ 1}` | no | none |
| all finite TOP-free closed terms | no | none |

Mixed classes split whenever one side is killable. For example, all behaviors
together with `{⊥, I}` split by `s₂ (DIV s₁)`.

Small cases worth checking first are in the table. The `n = 0` branch of
necessity is the easiest place to make an off-by-one error.

## Killable classes are down-sets

A class killable at `n` lies below one killable term:

```text
Uₙ = λa₁…aₙ. DIV a₁ | … | DIV aₙ        (U₀ = ⊥)
```

**Lemma (conjectured).** `s ⊥ⁿ = ⊥` iff `s ⊑ Uₙ`. So the largest class
killable at `n` is the principal ideal `↓Uₙ`, and `Uₙ ⊥ⁿ = ⊥` while `Uₙ ≠ ⊤`
for `n ≥ 1`.

- **Reverse direction.** It is monotonicity: `s ⊥ⁿ ⊑ Uₙ ⊥ⁿ = ⊥` by `div_bot`.
- **Forward direction.** Compare `s a₁ … aₙ` with `Uₙ a₁ … aₙ` at closed
  arguments.
  - If every `aᵢ = ⊥`, the left side is `s ⊥ⁿ = ⊥`.
  - Otherwise some `DIV aᵢ = ⊤`, so the right side is `⊤`.

  Hence `s a⃗ ⊑ Uₙ a⃗` for all `a⃗`, and extensionality of H\* gives
  `s ⊑ Uₙ`. The Lean proof needs the applicative form of the observation
  order at `n` arguments; `RobustHead.lean` and `AlgebraicCasts.lean` may
  already supply it.

Consequently, killable classes are closed under lower bounds and under joins,
including infinite ones, at a fixed `n`. They are not closed under
decorrelation, `C[a | b] ⊒ C[a] | C[b]`, which a search engine uses to relax a
choice. A TOP-free example, not yet checked:

```text
x_b = Y (λx w. b x w):   x_K = Y K = ⊥,   x_F = Y (K I) = I,   x_J = Y J
```

Every branch value lies in `{⊥, I}`, which is killable at 1. The relaxed value
`x_{K|F} = Y J` unfolds to `λy. Y J | y`. It lies above every projection
`λy₁…yₘ. yₘ`, so it is not killable. As a left conjunct it masks a refuted
right conjunct: `(Y J) ∘ ⊥ = λz. Y J` converges.

**Clipping.** Suppose every value that a hole can take lies in `↓Uₙ`. Then
`C[x] ⊑ C[Uₙ]` for every such `x`. For conjuncts in `{⊥, I}`, the tighter
bound `I` gives `C[x] ⊑ C[I]`. A refutation search may therefore replace a
conjunct by its promised bound instead of relaxing it. In particular,
`I ∘ ⊥ = ⊥` refutes in the example above. The promise of killability is
exactly the promise of a non-TOP upper bound for every value.

**Sequential conjunction.** On `{⊥, I}`, `x ∘ y = y ∘ x`, so the symmetric
semi-and `x ∘ y | y ∘ x` is redundant there. The two orders differ only when a
conjunct is `⊤`: `⊤ ∘ ⊥ = ⊤` but `⊥ ∘ ⊤ = ⊥`. The symmetric form is needed only
because the range of SEMI contains `⊤`. The simplification therefore depends
on the conjuncts excluding `⊤`, which is a killability promise, and not on the
whole program differing from `⊤`. A program can differ from `⊤` while a
conjunct equals `⊤`, for example `⊥ ∘ ⊤ = ⊥`.

## Consequences for casts

Every closure `t ⊒ I` fixes `⊤`, so the range of any cast contains `⊤` and is
never killable. Casting a subterm therefore never makes it splittable. A
restriction does, by promising that inputs exclude `⊤` and reach their head
within a bounded number of arguments, as semi-booleans restricted to `{⊥, I}`
do. For untyped search this means program-level conjunction is unavailable in
general. Splitting must happen in the search engine, by substituting certified
subterms, not inside the calculus.

## Further questions

- **More holes.** If every `Xₖ` contains `⊥` and a convergent member, is a
  `k`-hole conjunction definable iff all but at most one `Xₖ` are killable?
  Sufficiency nests `DIV` through the chain. Necessity would fix one
  convergent input in the hole that heads `c` and induct on the rest. A class
  `{⊥}` makes `c = ⊥` split anything, hence the hypothesis.
- **The design document's condition.** `pomagma-private/doc/nn_sat_design.md`
  conjectures splitting iff some applicative `D = [ ] A₁ … Aₖ` has `D[s] = I`
  for every convergent `s ∈ X`. That condition yields the split `D[s₁] D[s₂]`,
  hence killability by necessity above. Is the converse true, or does
  killability strictly include it?
- **The `↓Uₙ` lemma.** Which existing interface gives the applicative order
  at `n` closed arguments? Is `Y J = ⊤`? The masking example needs only that
  `Y J` is not killable.
- **Completed elements.** The statement quantifies over concrete behaviors
  only. No claim is made for arbitrary completed observation-lattice elements.
