# Conjunction contexts exist exactly for uniformly killable classes

This note records a theorem motivated by conflict-driven search over
lambda-join programs (`pomagma-private/doc/nn_sat_design.md`, section
"Certificates and splitting"). It asks when one term can compute the
conjunction of two convergence tests, and whether type casts such as SEMI are
needed to make that possible.

**Status: the binary and finite-family characterizations are proved in Lean.**
The binary theorem is
`Behavior.exists_splits_iff` in `Hstar/ConjunctionSplitting.lean`. The module
includes an explicit finite splitting term and a no-split theorem for classes
containing both BOT and TOP. `Hstar/ConjunctionBounds.lean` proves the
upper-bound characterization and refutes the stronger identity-extraction
condition. `Hstar/Archive/ConjunctionMany.lean` proves the several-hole extension,
including zero holes. No premise remains open for these concrete-behavior
characterizations.

## Motivation

A search engine wants to split a problem into conjuncts: two closed subterms
whose convergence together decides the whole. Within the calculus that needs a
context `C` with

```text
C[s₁, s₂] converges  iff  s₁ converges and s₂ converges.
```

The engine's designers want to know whether such contexts exist on all untyped
terms, or whether a cast such as SEMI is unavoidable. No context works on all
terms. Cast ranges containing both BOT and TOP do not admit a conjunction
context either. What makes splitting possible is a uniform bound on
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
contextual observation equality. SKJ means finite syntax built from the
combinators S, K, J and application, with S f g x = f x (g x), K x y = x,
and J x y = x ⊔ y; `⊔` is binary join. I is identity, and
`f ∘ g = λx. f (g x)` is composition. BOT, written `⊥`, is divergence.
TOP, written `⊤`, is the greatest behavior. Application is `app`, written by juxtaposition,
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
convergent member is a join of head normal forms
`λa₁…aⱼ. aᵢ P₁ … Pᵣ` with `i ≤ n`.
The head variable is reached within `n` arguments. TOP is never killed, since
`⊤ ⊥ⁿ = ⊤`.

## Binary characterization

```text
If ⊥ ∈ X₁ and ⊥ ∈ X₂, then some c splits X₁, X₂
iff X₁ or X₂ is uniformly killable.
```

When `X₂` is killable at `n`, an explicit splitting context is

```text
c = λs₁ s₂. s₂ (DIV s₁) … (DIV s₁)        (n copies of DIV s₁)
```

and `X₁` is unrestricted; it may contain `⊤`. The case where `X₁` is killable
is symmetric. The witness is `Term.conjunctionSplitter n`; `conjunctionSplitter_apply`
proves its exact application equation. It uses no new fixed point beyond the
existing finite implementation of DIV.

**Corollary (no universal conjunction).** No behavior splits a class
containing `⊥` together with `⊤` or with every last projection
`πₘ = λx₁…xₘ. xₘ`, since `πₘ ⊥ⁿ ≠ ⊥` for `m > n`. In particular no context
splits all finite TOP-free closed terms. The design document states this
corollary as a proposition and leaves the characterization as a conjecture.

## Checked Lean statement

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

## Proof structure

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

Represent the open expression `c v₁ v₂` as `HeadExpr (Fin 2)`, so both
holes are supplied before exposing its head. Monotonicity and the successful
input pair imply that this expression converges at the all-TOP environment.
`HeadExpr.hasHead_iff_top_ne_bot` supplies one symbolic head certificate, and
`HeadTest.bound` transports its lower bound to every environment.

- A TOP head or a fresh probe head retains TOP when both holes are BOT.
  The bound would give `⊤ ≤ ⊥`, contradicting `c ⊥ ⊥ = ⊥`.
- A first-hole head applied to `k` arguments yields
  `s ⊥ᵏ ≤ applyList (c s ⊥) probes = ⊥` for every `s ∈ X₁`.
  Thus `X₁` is killable at `k`.
- A second-hole head gives the same conclusion for `X₂`.

`applyList_bot_le` bounds every residual argument below by BOT. This preserves
one shared certificate and requires no normalization, linearity, or
join-freeness assumption on `c`. Supplying both holes first avoids a separate
short-arity case. The checked necessity theorem is
`Splits.uniformlyKillable_or`; sufficiency is `conjunctionSplitter_splits`,
and `Splits.swap` supplies the other orientation.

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

The formal characterization includes `n = 0` and classes containing only
divergence. The table gives mathematical examples; individual example
classifications are not all separate Lean declarations.

## Largest killable classes are principal ideals

A class killable at `n` lies below one killable term:

```text
Uₙ = λa₁…aₙ. DIV a₁ | … | DIV aₙ        (U₀ = ⊥)
```

**Checked lemma (`killed_iff_le_killableUpper`).** `s ⊥ⁿ = ⊥` iff `s ⊑ Uₙ`.
Here `⊑` is observational order, written `≤` in Lean. The explicit term is
`Term.killableUpper n`, and its behavior is `Behavior.killableUpper n`.
So the largest class killable at `n` is the principal ideal `↓Uₙ`, and `Uₙ ⊥ⁿ = ⊥` while `Uₙ ≠ ⊤`
for every `n`, including zero (`killableUpper_killed`, `killableUpper_ne_top`).

- **Reverse direction.** It is monotonicity: `s ⊥ⁿ ⊑ Uₙ ⊥ⁿ = ⊥` by `div_bot`.
- **Forward direction.** Compare `s a₁ … aₙ` with `Uₙ a₁ … aₙ` at closed
  arguments.
  - If every `aᵢ = ⊥`, the left side is `s ⊥ⁿ = ⊥`.
  - Otherwise some `DIV aᵢ = ⊤`, so the right side is `⊤`.

  Hence `s a₁ … aₙ ⊑ Uₙ a₁ … aₙ` for all `a₁ … aₙ`, and extensionality of H\* gives
  `s ⊑ Uₙ`. The Lean proof uses `Behavior.le_of_applyList_fin` from
  `Head/Readback.lean`; `killableUpper_apply` proves the finite term's exact
  evaluation equation.

Consequently, the largest class killable at a fixed `n` is closed under
lower bounds and under every supremum that exists in the concrete order.
An arbitrary subset need not itself be downward closed or join closed.
`killed_of_le`, `killed_sup_iff`, and `killed_of_isLUB` check these closure
properties of the largest class; `IsLUB` means “is a least upper bound.”
No existence of arbitrary suprema in the concrete order is assumed.

A killability promise need not survive decorrelation, `C[a | b] ⊒ C[a] | C[b]`, which a search engine uses to relax a
choice. A syntactically TOP-free illustration is:

```text
x_b = Y (λx w. b x w):   x_K = Y K = ⊥,   x_F = Y (K I) = I,   x_J = Y J
```

Here `Y` is the operational least-fixed-point combinator, `K = λx y. x`,
`F = λx y. y`, and `|` denotes binary join. The branch equations above are
an informal illustration rather than new checked declarations. Every branch
value lies in `{⊥, I}`, which is killable at 1. The relaxed value is TOP:
`fixed_join_eq_top` already proves `Y J = ⊤` in `StrictPairCompleteness.lean`.
Thus the relaxed value is not killable. As a left conjunct it masks a refuted
right conjunct: `(Y J) ∘ ⊥ = λz. Y J` converges.

**Clipping.** Suppose every value that a hole can take lies in `↓Uₙ`. Then
`C[x] ⊑ C[Uₙ]` for every such `x`. For conjuncts in `{⊥, I}`, the tighter
bound `I` gives `C[x] ⊑ C[I]`. A refutation search may therefore replace a
conjunct by its promised bound instead of relaxing it. In particular,
`I ∘ ⊥ = ⊥` refutes in the example above. The checked theorem
`uniformlyKillable_iff_exists_upper` makes this exact:
uniform killability is equivalent to **one common** non-TOP upper bound for
every value. Its companion `ne_top_iff_killed` proves that each individual
concrete behavior other than TOP has some finite all-BOT killing bound.
Individual bounds need not be uniform across a class.

**Sequential conjunction.** On `{⊥, I}`, `x ∘ y = y ∘ x`, so the symmetric
semi-and `x ∘ y | y ∘ x` is redundant there. The two orders differ only when a
conjunct is `⊤`: `⊤ ∘ ⊥ = ⊤` but `⊥ ∘ ⊤ = ⊥`. The symmetric form is needed only
because the range of SEMI contains `⊤`. The simplification therefore depends
on the conjuncts excluding `⊤`, which is a killability promise, and not on the
whole program differing from `⊤`. A program can differ from `⊤` while a
conjunct equals `⊤`, for example `⊥ ∘ ⊤ = ⊥`. This is a statement about
algebraic symmetry only: the symmetric expression is not a convergence
splitter on the whole range of SEMI, since it converges at `(TOP, BOT)`.

## Consequences for casts

Every closure `t ⊒ I` fixes `⊤`, so the range of any cast contains `⊤` and is
never killable. If the range also contains BOT, `not_splits_of_bot_top_mem`
rules out a conjunction context on that range. This qualification is needed:
UNIT has range `{I, TOP}`, which admits a constant convergent splitter because
all its members converge (`unitCast_range`). UNIT raises BOT to I and does
not preserve the original convergence test. A restriction can enable splitting, by promising that inputs exclude `⊤` and reach their head
within a bounded number of arguments, as semi-booleans restricted to `{⊥, I}`
do. For untyped search this means program-level conjunction is unavailable in
general. Splitting must happen in the search engine, by substituting certified
subterms, not inside the calculus.

## Finite families of holes

Let `classes : Fin count → Set Behavior` be a finite family, with every
class containing BOT and a convergent member. `count` is the number of
holes; `Fin count` indexes positions from zero through `count - 1`.
A finite conjunction context exists exactly when **all but at most one class
are uniformly killable** (`exists_splitsMany_iff`):

```lean
theorem exists_splitsMany_iff {count : Nat}
    (classes : Fin count → Set Behavior)
    (hbot : ∀ i, ⊥ ∈ classes i)
    (hw : ∀ i, ∃ w ∈ classes i, w ≠ ⊥) :
    (∃ c, SplitsMany c classes) ↔ AllButOneKillable classes
```

`SplitsMany c classes` requires, at every environment `env` selecting a
member of each class, convergence of `applyList c (List.ofFn env).reverse`
exactly when every selected input converges. The reversed list matches the
compiler's binder order: index zero is the innermost binder. `List.ofFn`
forms the finite list of environment entries in increasing index order.
`AllButOneKillable classes` permits either no exempt index (`none`) or one
exempt index (`some i`); every other class is uniformly killable.

**Necessity.** Fix one convergent member in every position except an arbitrary
pair. `SplitsMany.pair` compiles a binary context, preserving one shared
choice at every occurrence. The binary theorem says that at least one class
in this pair is killable. Therefore there cannot be two nonkillable classes.

**Sufficiency.** Start with the exempt hole, if there is one, and fold the
explicit binary splitter over the other holes, using each class's killing
bound. With no exemption start from I, which is convergent. The finite
expression is compiled by `Expr.abstractAll`, whose application equation
proves the contract. `exists_splitsMany_of_allButOneKillable` needs neither
class-membership hypothesis; those hypotheses are used only in necessity.
The zero-hole case is included and has an always-convergent witness.

The convergent-member hypothesis matters. A class containing only BOT makes
the conjunction always false, so the constant divergent context splits any
remaining classes (`bot_splitsMany_of_eq_bot`).

## Resolved comparisons and semantic limits

- **Identity extraction: refuted as a characterization.** The stronger
  condition asks for a fixed applicative context `D[s] = s A₁ … Aₖ` taking
  every convergent member to I. The class `{⊥, DIV}` is uniformly killable
  at one (`uniformlyKillable_bot_div`), but no argument list extracts I
  even from DIV alone (`div_spine_ne_identity`). With no arguments DIV is
  not I; after the first argument it is BOT or TOP, and remains so.
  `killable_not_identity_extractable` packages the checked counterexample.
  The sibling design document now states the killability conjecture itself;
  the stronger extraction condition is retained here only as a comparison.
- **Largest bounds and `Y J`: resolved.** The `↓Uₙ` characterization is
  `killed_iff_le_killableUpper`; `↓Uₙ` denotes the set of behaviors below Uₙ.
  `fixed_join_eq_top` proves `Y J = ⊤`.
- **Completed elements.** The statement quantifies over concrete behaviors
  only. No claim is made for arbitrary completed observation-lattice elements.

## Verification checkpoint

The binary, upper-bound, and finite-family characterizations and the
identity-extraction counterexample are integrated into the library entry
point and pinned in `Test/Headlines.lean`. Reproduce focused checks with:

```sh
lake build Hstar.ConjunctionSplitting Hstar.ConjunctionBounds Hstar.Archive.ConjunctionMany
lake env leanchecker Hstar.ConjunctionSplitting
lake env leanchecker Hstar.ConjunctionBounds
lake env leanchecker Hstar.Archive.ConjunctionMany
lake env leanchecker --fresh Hstar.ConjunctionBounds
lake env leanchecker --fresh Hstar.Archive.ConjunctionMany
lake test
```

Final checkpoint: focused and full builds, `lake test`, ordinary kernel
replay, and fresh kernel replay passed for all three proof modules.
The pinned axiom audit uses only
Lean's standard `propext` (propositional extensionality), `Classical.choice`
(choice), and `Quot.sound` (quotient soundness). Replay uses Lean's kernel;
it is not an implementation-independent verifier. The semantic scope is
concrete behaviors only; no operation on arbitrary completed elements is
introduced.
