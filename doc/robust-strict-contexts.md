# Robust strict contexts are callback contexts

This note proves a finite-context characterization motivated by neurally guided search over
lambda-join programs (`pomagma-private/doc/guided_search_design.md`). It asks
which contexts let a search engine prove a parent by proving a subterm
converges, without knowing *what* the subterm converges to.

The finite-context conjecture is proved in Lean. The principal theorem is
`Bohm.robustArgs_iff_of_strict` in `Hstar/BohmStrictCallbacks.lean`. It
quantifies over all concrete observation behaviors as inputs, including TOP.
The argument and exact semantic scope are recorded below.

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
be searched independently. Multiplication of success probabilities also
requires a probabilistic independence assumption. The theorem characterizes
these contexts. It says they are callback
contexts: the hole only ever calls back into terms whose heads it cannot
control. Tuples, boxes, and their compositions are the motivating examples.
The characterization limits how far independent decomposition can go beyond
tuples.

## Setting

Work in H\*, the contextual observation semantics of the nondeterministic
lambda-join calculus, using finite Böhm trees (`Hstar/Bohm.lean`). BOT, also
written `⊥`, is divergence; TOP, also written `⊤`, is the greatest observation
behavior. The operators `|` and `⊔` denote binary join, and `⨆` denotes a
supremum. Juxtaposition denotes application and `λx.` binds a variable.
The identity is `I = λx. x`; `K = λx y. x` ignores its second argument.
Contexts contain no TOP node. The motivating witness class also excludes
TOP; the checked sufficiency theorem permits all concrete inputs. A term
*converges* iff its behavior is not BOT, equivalently it has a head normal
form (or exposes TOP in the extended syntax).

Let `C` be a finite Böhm tree with one distinguished free variable `v`,
occurring at most once on each root-to-leaf path, including paths through
head arguments. Write `C[w]` for substitution of a closed term `w`.

**Strict.** `C[BOT] = BOT`.

**Robust.** For every TOP-free closed `w`, if `w` converges then `C[w]`
converges.

**Rigid.** A head normal form `λz₁…zₘ. y P₁ … Pᵣ` is rigid iff its head
variable `y` is not one of its own binders `z₁…zₘ`, and `y ≠ v`. A Böhm tree
is rigid if and only if (iff) some summand of its top-level join is rigid. In de Bruijn terms,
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

## Finite-context theorem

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

The checked proof uses finite contexts and one uniform finite killing bound.
For arbitrary converging inputs, the existing symbolic head-exposure theorem
supplies the finite certificate used in sufficiency. No normalization or
finiteness assumption on those inputs is needed.

## Checked Lean interface

`Nat` denotes natural numbers. `Bohm n` is the type of finite trees with `n`
free variables, indexed by `Fin n`, the natural numbers from zero through
`n - 1`. `Bool` is the type of Boolean values, and `Prop` is the type of
logical propositions. `Observation.Behavior` is the concrete quotient by
contextual observation equality; it is not an arbitrary element of the
completed observation lattice. A variable environment assigns a behavior
to each free variable, and `Bohm.denote` evaluates a tree in that environment.

For `C : Bohm 1`, the definitions are:

```lean
def Bohm.fill (C : Bohm 1) (w : Observation.Behavior) :=
  C.denote (Fin.cases w Fin.elim0)

def Bohm.Robust (C : Bohm 1) : Prop :=
  ∀ w : Observation.Behavior, w ≠ ⊥ → C.fill w ≠ ⊥

def Bohm.robustArgs (C : Bohm 1) : Bool :=
  (List.range (C.maxArgs + 1)).all (fun i => C.goodAt 0 i)
```

`Fin.cases w Fin.elim0` is the one-variable environment assigning `w` to the
hole. `C.maxArgs` is the largest argument count of a surviving root head.
`List.range (C.maxArgs + 1)` lists zero through that maximum, inclusive.
Lean uses zero-based positions: `C.goodAt 0 i` is exactly the branch
condition at position `i + 1` in the mathematical statement. The final
checked position also detects whether any surviving branch exists.
The procedure is structurally recursive and needs no execution fuel.

The exact theorem, in namespace `Hstar`, is:

```lean
theorem Bohm.robustArgs_iff_of_strict (C : Bohm 1)
    (ht : C.topFree = true)
    (hl : C.holeLinear 0 = true)
    (hs : C.fill ⊥ = ⊥) :
    C.robustArgs = true ↔ C.Robust
```

`topFree` excludes TOP nodes everywhere. `holeLinear` enforces at most one
hole occurrence per root-to-leaf path. Strictness is semantic equality with
BOT after filling the hole with BOT. `Bohm.callback_of_strict` derives the
callback grammar from these hypotheses using `strictHeads_iff` on `.lam C`.
A callback has only hole-headed surviving branches, with hole-free arguments.
Here `Bohm.callback` names the head and occurrence grammar; the rigidity
coverage test is the additional condition that establishes robustness.
Consequently, the argument check may designate all its initially free
variables as external without counting the hole as a rigid head.

`Bohm.robustArgs_iff_finite`, with the same hypotheses, proves equivalence
with testing all converging finite TOP-free `w : Bohm 0`. This establishes
the original restricted-input statement: necessity needs only these finite
witnesses, while sufficiency holds for every concrete behavior. The finite
witnesses compile through `Bohm.compile`, with exact denotation given by
`Bohm.denote_compile`; no implementation of the checker in the object
calculus is claimed or required.

`Bohm.singleBranch_robust_iff` proves the single-branch corollary. Its
`Bohm.singleBranch` constructor binds all external variables except the hole
around one head application. The hypotheses require TOP-free arguments
without hole occurrences; its conclusion is robustness exactly when all
arguments have rigid heads.

The existing `Bohm.substTop` substitutes TOP, not an arbitrary witness, and
is not used as general hole substitution.

## Checked dependency path

1. [`BohmRigidity.lean`](../Hstar/BohmRigidity.lean):
   `Bohm.hasRigid_denote_top` makes rigid arguments denote TOP when their
   external variables are assigned TOP. `Bohm.hasRigid_false_bot_probe`
   kills non-rigid TOP-free arguments with a BOT list at least as long as
   `Bohm.rootBinders`. The bound is uniform over external assignments.
   `Bohm.denote_eq_of_avoids` justifies changing the hole assignment inside
   hole-free arguments. Ordinary binders change variable scope; ignored
   binders contribute only to argument consumption.
2. [`BohmKillingWitness.lean`](../Hstar/BohmKillingWitness.lean):
   `Bohm.killingWitness i width` is the finite closed witness selecting
   zero-based position `i` and applying it to `width` BOTs.
   `killingWitness_topFree`, `killingWitness_ne_bot`, and
   `killingWitness_applyList` prove TOP exclusion, convergence, and its
   exact action, including trailing arguments.
3. [`RobustHead.lean`](../Hstar/RobustHead.lean):
   `Observation.Behavior.exists_headPosition` derives from
   `Observation.converges_head_bound` one shared position for every
   nonbottom input. Lists stopping before that position, or supplying TOP
   there, converge when applied to the input. This includes TOP-producing
   inputs and does not distribute arbitrary functions over argument joins.
4. [`BohmRobustness.lean`](../Hstar/BohmRobustness.lean):
   `Bohm.goodAt_sound` handles sufficiency branch by branch.
   `Bohm.goodAt_false_bot` proves exact BOT output at a failed position.
   `Bohm.robustArgs_counterexample` returns a position and a finite TOP-free
   converging witness with BOT output, using `C.weight` as one shared bound.
   `Bohm.robustArgs_iff` combines soundness and completeness for the callback
   grammar. `Bohm.robustArgs_iff_goodAt` proves that the finite Boolean check
   is equivalent to the condition at every natural-number position.
5. [`BohmStrictCallbacks.lean`](../Hstar/BohmStrictCallbacks.lean):
   `Bohm.robustArgs_iff_of_strict` discharges the original context hypotheses;
   `Bohm.robustArgs_iff_finite` and `Bohm.singleBranch_robust_iff` give the
   restricted-input equivalence and single-branch corollary.
6. [`RobustContextExamples.lean`](../Hstar/RobustContextExamples.lean):
   the table's examples, BOT, joins inside arguments, ignored binders,
   trailing arguments, and the boundary with TOP-containing contexts.

No mathematical premise remains open for the stated finite-context theorem.

## Verification

The full build, ordinary kernel replay of the main theorem and example
modules, and fresh replay of the example module all pass. The example
module imports all new proof modules. Reproduce the checks with:

```sh
lake build Hstar.RobustContextExamples
lake build
lake env leanchecker Hstar.BohmStrictCallbacks
lake env leanchecker Hstar.RobustContextExamples
lake env leanchecker --fresh Hstar.RobustContextExamples
```

The axiom audit of `robustArgs_iff_of_strict`, `robustArgs_iff_finite`,
`singleBranch_robust_iff`, `robustArgs_counterexample`, and the shared-join
and TOP-boundary examples reports only `propext` (propositional
extensionality), `Classical.choice` (choice), and `Quot.sound` (quotient
soundness). There are no placeholder proofs, added calculus axioms, or
unchecked evaluation shortcuts. Reproduce the audit with:

```sh
cat > /tmp/hstar-robust-axioms.lean <<'EOF'
import Hstar.RobustContextExamples
#print axioms Hstar.Bohm.robustArgs_iff_of_strict
#print axioms Hstar.Bohm.robustArgs_iff_finite
#print axioms Hstar.Bohm.singleBranch_robust_iff
#print axioms Hstar.Bohm.robustArgs_counterexample
#print axioms Hstar.RobustContextExamples.sharedJoin_robust
#print axioms Hstar.RobustContextExamples.topArgument_robust
EOF
lake env lean /tmp/hstar-robust-axioms.lean
```

Kernel replay uses Lean's kernel; it is not an implementation-independent
verification.

## Scope and further questions

- **Infinite contexts:** not covered. Necessity requires a common finite
  killing bound; the finite proof does not establish one for infinite
  branch or argument families.
- **Several holes:** not covered. A statement needs precise joint strictness,
  occurrence, and head-provenance hypotheses before extending this proof.
- **TOP inputs:** covered, including inputs whose exposed head is TOP.
- **TOP inside contexts:** excluded. The literal rigidity condition would
  need to change: `v TOP` is robust but TOP is not rigid under this note's
  definition. The example module checks this boundary.
- **Completed elements:** no application operation or robustness theorem
  for arbitrary completed observation-lattice elements is asserted.
