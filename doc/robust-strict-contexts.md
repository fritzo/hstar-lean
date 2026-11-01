# Robust strict contexts are callback contexts

This note states a conjecture motivated by neurally guided search over
lambda-join programs (`pomagma-private/doc/guided_search_design.md`). It asks
which contexts let a search engine prove a parent by proving a subterm
converges, without knowing *what* the subterm converges to.

The conjecture is being formalized for finite contexts. The dependency plan
and checked status are recorded below; the proof sketch is not itself a
checked theorem.

## Motivation

The search engine splits a program into a context and a subterm, `M = C[N]`.
If `C` is strict, `C[BOT] = BOT`, then refuting `N` refutes `M`. The converse
fails: `N` may converge while `C[N]` diverges. For example, with

```text
C[v] = λf. v (λx. x x) f        (strict: v is the head)
N    = λa. a a                  (converges)
C[N] = λf. (λx. x x)(λx. x x) f = BOT
```

Search wants contexts where convergence of the subterm *guarantees*
convergence of the whole, for every possible witness. Then the subterm can
be searched independently, and success probabilities multiply. The
conjecture characterizes these contexts. It says they are callback
contexts: the hole only ever calls back into terms whose heads it cannot
control. Tuples, boxes, and their compositions are the motivating examples.
The characterization limits how far independent decomposition can go beyond
tuples.

## Setting

Work in H\* with joins, using Böhm trees (`Hstar/Bohm.lean`). Exclude TOP
throughout: contexts and witnesses are TOP-free. A term *converges* iff its
Böhm tree is not BOT, that is, iff it has a head normal form.

Let `C` be a Böhm tree with one distinguished free variable `v`, occurring at
most once on each branch. Write `C[w]` for substitution of a closed term `w`.

**Strict.** `C[BOT] = BOT`.

**Robust.** For every TOP-free closed `w`, if `w` converges then `C[w]`
converges.

**Rigid.** A head normal form `λz₁…zₘ. y P₁ … Pᵣ` is rigid iff its head
variable `y` is not one of its own binders `z₁…zₘ`, and `y ≠ v`. A Böhm tree
is rigid iff some summand of its top-level join is rigid. In de Bruijn terms,
the head index is at least the number of leading ordinary lambda binders.
An ignored (`kon`) binder consumes an argument but introduces no variable,
so it contributes to application bounds, not to the head-index threshold.

Examples of rigid arguments, where `x` is bound by `C` outside the argument:
`x`, `K x`, `λz. x z z`, `x BOT`, and `x (λz. z) | λz. z`. Non-rigid examples:
`I`, `λz. z x`, `λz₁ z₂. z₂`, and `BOT`.

## Normal form of strict contexts

By `Bohm.strictHeads` (`Hstar/BohmStrictness.lean`), a strict `C` has every
non-BOT top-level summand headed by `v`. After dropping BOT summands,

```text
C = ⊔_b  λx̄_b. v N^b_1 … N^b_{k_b}
```

with finitely many branches `b`, each with `k_b` arguments.

## Conjecture

A strict TOP-free context `C` as above is robust iff

```text
for every i ≥ 1, some branch b has k_b < i or N^b_i rigid.
```

When there is at least one surviving branch, equivalently, for each argument
position `i ≤ min_b k_b`, some branch passes a rigid argument at position `i`.
With no surviving branch the context is BOT and is not robust.

**Single-branch corollary.** `C = λx̄. v N₁ … N_k` is robust iff every `N_i`
is rigid.

**Examples.**

| Context | Robust? | Reason |
|---|---|---|
| `v` | yes | no arguments |
| `λf. v f` (chain/box composition) | yes | `f` is rigid |
| `λf. v (K f) (f BOT)` | yes | both arguments rigid |
| `λf. v (λx. x x) f` | no | position 1 is non-rigid in the only branch |
| `v I y \| v y I` (with `y` bound outside) | yes | each position is rigid in some branch |
| `v I \| v I y` | no | position 1 is non-rigid in every branch |

The join example shows that branches can share the burden: neither branch is
robust alone, but a single witness `w` can only put one of its arguments in
head position.

## Proof sketch

**Sufficiency.** Let `w = λa₁…a_j. h M̄` be a head normal form (for a join,
use a converging summand and monotonicity of `C`). Consider `C[w]` branch by
branch.
- If `h` is not among `a₁…a_j`, every branch is in head normal form.
- If `h = a_i`, choose a branch `b` given by the hypothesis.
  - If `k_b < i`, then `a_i` remains a lambda-bound variable after `w`
    consumes the `k_b` arguments, so the result is a head normal form.
  - If `N^b_i` has a rigid summand `λz̄. y P̄`, the head reduces to that
    summand applied to some arguments. Its head `y` is untouched by those
    applications, so the result is a head normal form.

**Necessity.** Suppose position `i` violates the condition: every branch has
`k_b ≥ i` and `N^b_i` non-rigid. Every summand of every `N^b_i` is either BOT
or `λz₁…zₘ. z_l P̄` with `l ≤ m`. Let `n` exceed every such `m`, and take

```text
w = λa₁…a_i. a_i BOT … BOT        (n copies of BOT)
```

which is a head normal form. In each branch, `w` puts `N^b_i` in head
position and applies it to `n` BOTs. Each summand's head binder receives BOT,
so the branch reduces to BOT. Hence `C[w] = BOT`.

The sketch handles finitely many branches at the top level. Rigidity only
inspects one head normal form per argument, so no infinite Böhm-tree
reasoning should be needed beyond the top layer.

## Extensions

- **Several holes.** For `C[v₁,…,vₙ]` strict in each hole, conjecture that
  joint robustness holds iff each hole satisfies the condition above, where a
  rigid head must also differ from every hole. Otherwise one hole's witness
  could steer another's.
- **With TOP.** Allowing TOP adds witnesses that converge trivially, since
  `TOP N̄ = TOP`. It should not change the characterization, but it is out of
  scope for the search application.

## Intended Lean shape

A finite, fuel-indexed statement over `Bohm`, in the style of
`Bohm.strictHeads` and its `_sound`/`_complete` theorems:

```text
def Bohm.robustArgs : Nat → Bohm 1 → Bool        -- decidable condition
theorem robustArgs_sound    : ... robustArgs = true →
  ∀ w, converges w → converges (substTop C w)
theorem robustArgs_complete : strict C → (∀ w, converges w →
  converges (substTop C w)) → robustArgs = true
```

Necessity only needs the explicit witness `λā. a_i BOT…BOT`, which is a
finite Böhm tree.

## Formalization plan and status

The target context is a finite `C : Bohm 1`. Substitution is expressed by
`C.denote (Fin.cases w Fin.elim0)` for a concrete observation behavior `w`.
The existing `Bohm.substTop` replaces a variable by TOP and is not general
substitution. Strictness can be checked using `strictHeads_iff` on `.lam C`.
The single-occurrence hypothesis must ensure that arguments below a
hole-headed node contain no further occurrence of the hole.

The planned dependency path is:

1. Define rigid-head detection, TOP exclusion, and hole exclusion. Prove
   that non-rigid finite arguments are killed uniformly by a bounded list
   of BOT arguments. **Checked:** `Bohm.hasRigid_false_bot_probe`, with
   `Bohm.rootBinders` as a sufficient uniform bound. The environment may
   assign arbitrary values to designated external variables.
2. Construct the closed witness for each failed argument position, and
   prove exact BOT output in every branch with one shared bound.
   **Checked:** `Bohm.killingWitness`, `Bohm.goodAt_false_bot`, and
   `Bohm.robustArgs_counterexample`.
3. Prove sufficiency using `Observation.converges_head_bound`, which already
   extracts a finite head-position certificate from every converging code.
   This permits a stronger theorem quantifying over all concrete inputs,
   including TOP, without requiring TOP-free approximant extraction.
   **Checked:** `Observation.Behavior.exists_headPosition` and
   `Bohm.robustArgs_sound`.
4. Assemble a finite Boolean decision procedure, the equivalence theorem,
   the single-branch corollary, and the examples in this note.

`Hstar/BohmRigidity.lean` also proves `Bohm.hasRigid_denote_top`: assigning
TOP to the designated external heads makes every rigid argument denote TOP.
`Bohm.denote_eq_of_avoids` and `BohmArgs.values_eq_of_avoids` justify changing
the hole assignment inside hole-free arguments. The focused build
`lake build Hstar.BohmRigidity` passes.

`Bohm.robustArgs_iff` now proves the full decision equivalence under the
syntactic hypothesis `C.callback 0 = true` and TOP exclusion. A callback
context has only hole-headed surviving branches and has no hole occurrences
inside those branches' arguments. The checker inspects zero-based positions
from zero through the maximum branch arity, inclusive; the final position
also detects whether any surviving branch exists. No execution-fuel bound
is required.

**Next obligation:** connect the callback grammar to semantic strictness and
the original single-occurrence-per-path hypothesis, then check the
single-branch corollary and examples. This bridge is being developed in
`Hstar/BohmStrictCallbacks.lean`.
Infinite contexts and several holes remain separate questions; necessity
requires one uniform finite killing bound.
