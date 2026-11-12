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
C = ⊔_b  λx^b_1 … x^b_{m_b}. v N^b_1 … N^b_{k_b}
```

with finitely many branches `b`, each with `m_b` binders and `k_b` arguments.

## Finite-context theorem

A strict TOP-free context `C` as above is robust iff

```text
for every i ≥ 1, some branch b has k_b < i or N^b_i rigid.
```

When there is at least one surviving branch, equivalently, for each argument
position `i ≤ min_b k_b`, some branch passes a rigid argument at position `i`.
With no surviving branch the context is BOT and is not robust.

**Single-branch corollary.** `C = λx₁…xₘ. v N₁ … N_k` is robust iff every `N_i`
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

**Sufficiency.** Let `w = λa₁…a_j. h M₁ … Mᵣ` be a head normal form (for a join,
use a converging summand and monotonicity of `C`). Consider `C[w]` branch by
branch.
- If `h` is not among `a₁…a_j`, every branch is in head normal form.
- If `h = a_i`, choose a branch `b` given by the hypothesis.
  - If `k_b < i`, then `a_i` remains a lambda-bound variable after `w`
    consumes the `k_b` arguments, so the result is a head normal form.
  - If `N^b_i` has a rigid summand `λz₁…zₘ. y P₁ … Pᵣ`, the head reduces to that
    summand applied to some arguments. Its head `y` is untouched by those
    applications, so the result is a head normal form.

**Necessity.** Suppose position `i` violates the condition: every branch has
`k_b ≥ i` and `N^b_i` non-rigid. Every summand of every `N^b_i` is either BOT
or `λz₁…zₘ. z_l P₁ … Pᵣ` with `l ≤ m`. Let `n` exceed every such `m`, and take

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

## Runtime goals and resolutions

The search runtime needs more than the finite theorem, though in a different
direction. It needs several holes and contexts that may not normalize. It
needs only sufficiency, plus exact counterexamples where those are cheap.
The goals below retain the teammate's original proposals and record their
checked resolutions. R1, R2, and R3 name the three runtime goals below.
R1 is proved for the original bare-opaque test, including witnesses whose
payloads depend on bound variables. R2 needs shape-relative strictness, and
R3 is false under source occurrence counting; both have checked replacements.

### How the runtime uses the result

The runtime holds a frontier term `M = C[M₁, …, Mₙ]`. Here `C` is the
*skeleton*: it contains no JOIN and no TOP, and each hole `vₖ` occurs at most
once on every path. Each `Mₖ` is a search term in a strict position, called a
*conjunct*. The skeleton is produced by fueled head reduction, so it is a
term, not necessarily a finite Böhm tree. Its Böhm tree may be infinite,
for example through recursion.

Search finds head normal forms of each conjunct, one *leaf* at a time. Leaves
are grouped by their *head shape*, defined below. The runtime then wants to
know, for given shapes, whether convergence of every conjunct guarantees
convergence of the parent. If so, it multiplies the conjuncts' success
probabilities. If not, it conditions on a leaf group and continues reducing
the parent.

### A counterexample that sets the direction

Holes inside the arguments of other holes break robustness over *all*
witnesses, even for chains of boxes:

```text
C  = λf. v₁ (v₀ f)
w₁ = λa. a BOT              (converges)
w₀ = λb c. c                (converges)
C[w₁, w₀] = λf. w₀ f BOT = λf. BOT = BOT
```

`w₁` puts its argument `v₀ f` in head position with an extra trailing
argument, and `w₀` selects that trailing argument. With box witnesses
`wₖ = λg. g xₖ`, the same context always converges. So robustness of
multi-hole contexts must be stated relative to witness shapes. The runtime
can supply shapes, because it conditions on leaf groups by head shape anyway.

### Definitions

**Shape.** A closed TOP-free head normal form
`w = λa₁…a_j. a_i M₁ … M_r`, with `1 ≤ i ≤ j`, has shape `s = (j, i, r)`.
An ignored (`kon`) binder counts toward `j`, but it cannot be the head.

**Generic witness.** For a shape `s = (j, i, r)`, define

```text
G(s) = λa₁…a_j. a_i Y₁ … Y_r
```

where `Y₁ … Y_r` are fresh free variables, called *opaque*. They stand for
the unknown arguments of a real witness.

**Generic test.** Given a skeleton `C` and shapes `s₁ … sₙ`, head-reduce
`C[G(s₁), …, G(sₙ)]`. The test *passes* if reduction reaches a head normal
form whose head variable is not opaque. It *fails* if it reaches a head
normal form whose head is opaque. If head reduction does not terminate, the
test does not decide anything.

### Goal R1: exactness of the generic test (needed)

**Status: proved for the original generic test.** The finite certificate
and divergence results are in
[`GenericHeadTests.lean`](../Hstar/GenericHeadTests.lean), with explicit shape
templates in [`ShapeWitnesses.lean`](../Hstar/ShapeWitnesses.lean) and
multi-hole composition in [`RuntimeShapes.lean`](../Hstar/RuntimeShapes.lean).
The executable program uses `HeadShape.bareGeneric`, exactly the `G(s)`
definition above.

Real witness arguments may depend on the bound variables, so they cannot
in general be obtained by substituting fixed behaviors for the bare `Yₗ`.
The proof handles this using a second, lambda-lifted template:

```text
G⁺(j,i,r) = λa₁…a_j. a_i (Y₁ a₁…a_j) … (Y_r a₁…a_j).
```

Here each `Yₗ` is an opaque function of all witness inputs.
`Expr.abstractInputs_apply` and `HeadShape.generic_witness` prove exact
instantiation for arbitrary witness argument expressions. Both `G` and
`G⁺` give the same all-bottom witness and the same all-top witness, by
`bareGeneric_bottom`, `bareGeneric_top`, `generic_bottom`, and `generic_top`.
Every actual witness lies between those two behaviors
(`HeadShape.witness_within`). These common bounds validate the original
bare-opaque test even for binder-dependent payloads; no change to the
runtime's proposed test is needed.

`RuntimeShapes.pass_sound_witnesses` proves part 1 for every vector of
prescribed-shape witnesses. `RuntimeShapes.fail_counterexample` proves
part 2 for a join-free skeleton, returning the explicit finite
`HeadShape.bottomWitness` vector, all of whose members converge and have
the required shapes. Their payload expressions are BOT, and the compiled
witnesses contain no join primitive or explicit TOP constant.
`RuntimeShapes.pass_iff_all_shapes` states exactness for every terminated
join-free test as one equivalence: passing is
equivalent to convergence for every vector of witnesses with those shapes.
`RuntimeShapes.no_head_diverges` proves part 3 under genuine absence of a
symbolic head, not exhaustion of fuel. These theorems require neither
linearity nor normalization of the skeleton. Part 1 even permits joins in
the skeleton; the exact failure theorem requires the stated exclusion of
joins. The original goals follow as proposed, for comparison with the
checked interface:

For every term `C` with linear holes, every shape vector `(sₖ)`, and every
vector `(wₖ)` of closed TOP-free witnesses with `shape(wₖ) = sₖ`:

1. **Sufficiency.** If the generic test passes, then `C[(wₖ)]` converges.
2. **Necessity.** If the generic test fails, with opaque head `Y`, then
   there are witnesses of the same shapes with `C[(wₖ)] = BOT`. Take
   `Y := BOT` and the other opaque arguments arbitrary.
3. **Divergence.** If `C[G((sₖ))]` has no head normal form, then `C[(wₖ)]` has
   none for any witnesses of shapes `(sₖ)`.

Intuition: opaque variables never reach head position before the test
decides, so head reduction of `C[(wₖ)]` follows the same steps as head
reduction of `C[G((sₖ))]`. Part 1 is the soundness the runtime relies on.
Parts 2 and 3 make the test exact, so the runtime never multiplies when it
should condition. The statement is about terms, so it needs no finite-Böhm-tree
assumption on `C`. A passing test is a finite reduction certificate.

Variants that would also serve:
- witnesses that are joins of several head normal forms with the same shape;
- the statement in terms of `Observation.Behavior` with an environment that
  assigns arbitrary behaviors to opaque variables.

Check against the counterexample: with `s₁ = (1, 1, 1)` and
`s₀ = (2, 2, 0)`, the test reduces `λf. (λb c. c) f Y₁` to `λf. Y₁`, whose
head is opaque, so it fails. With box shapes `s₁ = s₀ = (1, 1, 1)`, it
reduces to `λf. f Y₀ Y₁` and passes.

### Goal R2: robustness over all shapes, with several holes (useful)

**Status: uniform strictness in every independent hole is degenerate for
two or more holes.** Under the literal meaning of strictness used in the
finite theorem, `C` is strict in hole `k` when replacing that hole by BOT
gives BOT for *every* assignment to the other holes. In
[`JointStrictness.lean`](../Hstar/JointStrictness.lean),
`Observation.HeadExpr.bot_of_strict_each` proves that two or more such
holes force BOT at every input vector. No finiteness of the Böhm tree,
linearity, or exclusion of joins is assumed. In fact, testing the vectors
with one BOT and every other input TOP already suffices
(`bot_of_all_killed`). Therefore `not_jointRobust_of_strict_each` rules out
an all-shapes robustness fast path under these uniform strictness
hypotheses. The runtime must express strictness relative to the conditioned
shape classes instead. `RuntimeShapes.StrictWithin` requires strictness only
when every *other* hole lies within its conditioned shape envelope.
`RuntimeShapes.strictWithin_iff_upperKilled` proves an exact criterion:
set the tested hole to BOT and every other hole to its shape's upper
envelope. The result is BOT if and only if this shape-relative strictness
holds. `RuntimeShapeExamples.boxes_strictWithin` checks that both holes of
the box chain satisfy it. R1 supplies the corresponding convergence route.

The following original proposal is retained to make the scope correction
explicit; its hypotheses do not yield a nontrivial multi-hole fast path:

This generalizes the finite theorem. Suppose `C` is strict in each hole.
Then `C[(wₖ)]` converges for all converging TOP-free witness vectors `(wₖ)` iff
`C` satisfies the coverage condition of this note for each hole, where a *rigid* head must
also differ from every hole. This R2 sense of rigid is stricter than the
earlier one.

The counterexample above shows that hole-headed arguments are never rigid in
this sense: `w_r = λa₁…aₘ. a_i BOT…BOT` and an outer `w_j` of large arity can
always select a trailing BOT. The runtime uses R2 only as a fast path
that needs no shape information. R1 is the general mechanism.

### Goal R3: linear contexts are additive (needed)

**Status: false as stated; a sufficient replacement is checked.**
`LambdaKappa.selfAppSkeleton_counterexample` in
[`RuntimeAdditivity.lean`](../Hstar/RuntimeAdditivity.lean) uses
`C[v] = (λx. x x) v`. This skeleton has no join or TOP, contains exactly one
hole occurrence in total, and is strict. After beta reduction the hole is
duplicated. The closed witnesses `a = λf. f K BOT` and
`b = λf. f (K I) BOT` satisfy `a a = BOT`, `b b = BOT`, and
`a b = I`. Thus `C[a] | C[b] = BOT` while `C[a | b]` converges.
`LambdaKappa.normalArgumentContext_counterexample` also checks the finite
normal context `λf. f v`: it has one hole occurrence per path and fails
additivity without any pending beta reduction. This second example is not
strict; the first one is strict in the source-level sense.

The repaired condition `LambdaKappa.headAdditive` permits the hole through
function positions, joins, and binders, but requires application arguments
to be hole-free. `LambdaKappa.fill_sup_of_headAdditive` proves exact join
preservation for every context satisfying this condition, without a
normalization assumption. `LambdaKappa.denote_sup_of_headAdditive` gives the
corresponding environment theorem. The original proposed statement follows,
so its failure is explicit rather than silently replaced:

If the hole `v` occurs at most once on every path of `C`, then

```text
C[a | b] = C[a] | C[b].
```

Conditioning by separate parent branches therefore requires a proved
additivity condition, such as `headAdditive`. Source occurrence counting
alone cannot justify that split. R1 remains a valid convergence test for
more general contexts, but does not establish this partition identity.

### Not a theorem: probabilistic independence

R1 makes the residual factor exactly 1 when the test passes. Multiplying the
conjuncts' *estimated* success probabilities additionally assumes that those
estimates are independent. That is a modeling assumption of the search
design, and no proof is expected.

### Runtime theorem interfaces and verification

In Lean, `HeadShape` records `(binders, selected, arity)`. `selected` is
zero-based in application order: the note's `(j,i,r)` becomes `(j,i-1,r)`.
`HeadShape.witness` compiles the head form with arbitrary argument
expressions using the existing finite combinatory compiler. `HasShape`
means that a behavior has such a representative; it does not assert that
head shape is unique under observational equality. `HeadShape.Within` is
the interval between the all-bottom and all-top shape witnesses. Every
prescribed-shape witness is within this interval, and
`HeadShape.within_sup` proves closure under joins without distributing
arbitrary functions over their arguments.

`RuntimeShapes.program C shapes` substitutes the original bare-opaque
templates into an arbitrary open combinatory program `C`. Opaque variables
are indexed by both the hole and its payload position, preserving one
shared opaque value wherever that witness is used. The lambda-lifted
template supplies the separate bound-variable-dependent witness contract.
`HeadTest` is a finite symbolic head-reduction certificate with additional fresh binder
probes. Its passing results have a probe head (or TOP), while failing
results have an opaque head.

The source-language bridges in
[`RuntimeShapeSource.lean`](../Hstar/RuntimeShapeSource.lean) are
`LambdaKappa.shape_test_pass`, `LambdaKappa.shape_test_fail`, and
`LambdaKappa.shape_no_head_diverges`. These use the existing verified
compilation and impose no normalization assumption. Failure assumes the
source `skeleton` check, excluding JOIN and TOP. Here JOIN means a binary
join node, not application of an arbitrary variable that might receive a
nondeterministic behavior.

[`GenericHeadEvaluation.lean`](../Hstar/GenericHeadEvaluation.lean) supplies
the bounded evaluator `HeadExpr.checkHead fuel probes program`, returning
`some true`, `some false`, or `none`. The first two results have proved
certificate and semantic contracts; `none` is inconclusive. `fuel` bounds
symbolic reduction steps, while `probes` supplies a fixed number of fresh
arguments for exposing binders. In particular, `none` is never used to
prove divergence. `HeadExpr.no_head_diverges` instead assumes absence of
*every* finite symbolic head certificate.

[`RuntimeShapeExamples.lean`](../Hstar/RuntimeShapeExamples.lean) checks the
passing box-chain vector and failing mixed vector from R1 on the actual
compiled source term. It also checks binder-dependent payloads, joins of
same-shape witnesses, shape-relative strictness of both holes, and a genuine
divergent self-application program. The strictness obstruction already has a
finite TOP-free identity input vector
(`HeadExpr.strict_each_identity_counterexample`).

The focused and full builds, ordinary kernel replay, fresh replay, and the
axiom audit all pass. The final runtime example module imports every new
proof module. Reproduce the checks with:

```sh
lake build Hstar.RuntimeShapeExamples
lake build
lake env leanchecker Hstar.RuntimeShapeExamples
lake env leanchecker --fresh Hstar.RuntimeShapeExamples
```

The audited runtime equivalence, counterexamples, divergence, strictness,
additivity, evaluator contracts, and examples use only subsets of
`propext`, `Classical.choice`, and `Quot.sound`, whose meanings are given in
the finite-context verification section. There are no added calculus
axioms, placeholder proofs, or unchecked evaluation shortcuts. Reproduce
the main runtime audit with:

```sh
cat > /tmp/hstar-runtime-axioms.lean <<'EOF'
import Hstar.RuntimeShapeExamples
#print axioms Hstar.RuntimeShapes.pass_iff_all_shapes
#print axioms Hstar.RuntimeShapes.fail_counterexample
#print axioms Hstar.RuntimeShapes.no_head_diverges
#print axioms Hstar.Observation.HeadExpr.bot_of_strict_each
#print axioms Hstar.RuntimeShapes.strictWithin_iff_upperKilled
#print axioms Hstar.LambdaKappa.fill_sup_of_headAdditive
#print axioms Hstar.LambdaKappa.selfAppSkeleton_counterexample
#print axioms Hstar.LambdaKappa.normalArgumentContext_counterexample
#print axioms Hstar.Observation.HeadExpr.checkHead_true_sound
#print axioms Hstar.Observation.HeadExpr.checkHead_false_bot
#print axioms Hstar.RuntimeShapeExamples.boxes_pass
#print axioms Hstar.RuntimeShapeExamples.mixed_fail
#print axioms Hstar.RuntimeShapeExamples.boxes_strictWithin
EOF
lake env lean /tmp/hstar-runtime-axioms.lean
```

No mathematical proof obligation remains for R1 or the stated replacements
for R2 and R3. The finite-context verification recorded earlier is unchanged.

## Scope and further questions

- **Infinite Böhm trees:** the unrestricted finite-context characterization
  still requires a common finite killing bound. The runtime shape theorems
  do cover finite source programs with infinite Böhm trees; no normalization
  of those programs is assumed.
- **Several holes:** covered by the runtime shape theorems. Uniform untyped
  strictness in each of two or more independent holes is degenerate;
  shape-relative strictness has the checked replacement described in R2.
- **TOP inputs:** the finite-context theorem covers every concrete input,
  including inputs whose exposed head is TOP. Runtime shapes quantify over
  their specified witness classes.
- **TOP inside contexts:** excluded from the finite rigidity
  characterization, though runtime passing certificates permit it. The
  literal finite rigidity condition would need to change: `v TOP` is robust but TOP is not rigid under this note's
  definition. The example module checks this boundary.
- **Completed elements:** no application operation or robustness theorem
  for arbitrary completed observation-lattice elements is asserted.
