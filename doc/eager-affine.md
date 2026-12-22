# Eager affine reduction

This development uses the finite scoped syntax `LambdaKappa n`, where `n`
counts the available free indices. The syntax has lambda binders, constant
function binders (kappa), application, binary join, TOP (greatest behavior)
and BOT (least behavior). The meaning of an open term is
`LambdaKappa.denote env t` in the concrete contextual observation quotient,
where `env` assigns a behavior to each free index.

[Data as affine terms](data-as-affine-terms.md) asks which behaviors have
at least one affine spelling. The [basis theorem](../Hstar/AffineData/Basis.lean)
`Hstar.AffineData.affine_iff` relates that property to `IsAffine` below.
The copy policy checks the particular term being rebuilt.

## Checked contracts

- The metadata definitions cover occurrence counts, materialization
  affinity, normality, head normality and weighted
  complexity. `isAffine_eq_true` reflects the proposition `IsAffine` into a
  Boolean test. Affinity is hereditary, excludes binary joins and requires
  each variable to occur at most once in each subtree. [Metadata Lean module](../Hstar/LambdaKappa/Metadata.lean)
- `EagerStep.sound` covers every copy policy and environment. `WeakLE.sound` verifies positive
  subsumption certificates. `HeadWitness.nonbottom` verifies negative
  divergence certificates by assigning TOP to all free variables.
  `isConst_discards` gives independence of the next argument. For example,
  the kappa binder around the identity returns the identity at every
  argument, and the result differs from the original binder. [Local rules Lean module](../Hstar/LambdaKappa/Eager.lean)
- The executable constructors handle eager binders, binary join
  simplification at TOP and BOT, and certified root application selection. `EagerBuild.sound` checks
  finite bottom-up rebuild derivations using these operations. Associativity,
  commutativity and subsumption of joins are separate local certificates. [Constructors Lean module](../Hstar/LambdaKappa/EagerConstructors.lean)
- Raw substitution adds exactly `k * (s - 1)` nodes, where `k` is the number of substituted
  occurrences and `s` is the argument's node count. When each constructor
  costs at least one, a cap `C` on argument complexity bounds this increase
  by `k * (C - 1)`. Index successors can increase complexity without
  changing affinity or the number of nodes. Binary join distribution can
  grow a term even when copying only one-node arguments. [Size Lean module](../Hstar/LambdaKappa/EagerSize.lean)
- The uncapped affine copy policy admits a guarded trace with input size `8 * k + 10` and output size `6 * 2^(k + 1) - 4`.
  The source contains a suspended chain of duplicators. Replacing the
  shared free variable with closed identity makes the first pair of copies
  affine. Each subsequent application packages two copies of the previous
  result behind a fresh lambda. [Growth Lean module](../Hstar/LambdaKappa/EagerGrowth.lean)
- The join example checks a complete binary rebuild derivation for one
  outer application. Substitution of TOP
  exposes a join with `m + 1` distinct variable heads under `m` constant
  binders. Rebuilding distributes those binders over the join. The input
  has `3 * m + 11` nodes and the output has `(m + 1) * (m + 3) + m`.
  This refutes a uniform linear bound for atoms-only copying and gives the
  same lower bound for a complexity cap that admits TOP. Node counts are
  for expanded trees. `eager_atoms_quadratic_distinct` also exhibits
  `(m + 1)^2` distinct scoped subterms, one for each head and binder
  count. [Join growth Lean module](../Hstar/LambdaKappa/EagerJoinGrowth.lean)

- `EagerBuild.deterministic` proves syntactic uniqueness of completed
  builds. `not_eagerBuild_delta_self` rules out a finite build of the
  self-applying duplicator if the policy admits the duplicator itself.
  [Determinism and termination boundary](../Hstar/LambdaKappa/EagerDeterminism.lean)
- Every completed atoms-only rebuild has at most `(s + 1)^2` output
  nodes, where `s` is its input node count. The proof bounds both the
  number of joins and the maximum node count of a tree obtained by
  choosing one child at every join. Together with the join example,
  the upper bound gives quadratic worst-case growth for completed builds.
  [Quadratic upper bound](../Hstar/LambdaKappa/EagerJoinBound.lean)

- `eagerBuild_atoms_joinFree` constructs a finite build for every
  join-free atoms-only input. The lexicographic measure first counts nodes,
  then sums the node counts of all lambda bodies. The second component
  decreases when a size-preserving beta rule moves into a lambda body.
  [Join-free termination](../Hstar/LambdaKappa/EagerTermination.lean)
- `eagerBuildAtoms` and `eagerBuild_atoms_total` extend atoms-only
  termination to arbitrary finite inputs with joins, using a computable
  outer induction on `(joinCount, projectionSize)` and an inner induction on
  `projectionSize` of the application head.
  [Full atoms-only termination](../Hstar/LambdaKappa/EagerTerminationJoin.lean)
- `EagerBuildWithFacts` models constructor intern-cache facts (`affine.facts`).
  `EagerBuildWithFacts.sound` and `EagerBuildWithFacts.deterministic` verify
  soundness and fixed-table determinism. `ClosedFactTable.toFactTable_renameStable`
  and `EagerBuildWithFacts.shift_closed_atoms` prove that closed facts commute
  with injective renamings and shifts under atoms-only copying, while
  `open_fact_breaks_shift_commutation` checks an open-fact counterexample
  modeled on `APP(DELTA, APP(0, 0)) -> APP(APP(0, 0), APP(0, 0))`.
  `sound_closed_fact_breaks_termination` shows that even a sound, closed,
  rename-stable fact can break eager build termination by returning a binder
  that triggers an enclosing linear beta redex; `FactTable.JoinFreeShrinking`
  recovers join-free termination (`eagerBuildWithFacts_atoms_joinFree`), and
  `FactTable.SuspendedTargets` preserves positive fuel charging across build
  and step (`FueledStepWithFacts.cost_pos_after_build_atoms`).
  [Constructor facts](../Hstar/LambdaKappa/Facts.lean)
- `Pidgin`, `toPidgin`, `convert`, and the partial-application readback
  `toTerm` implement bracket abstraction and readback on the pure
  `{TOP, BOT, I, K, B, C, W, S, J}`
  plus `COMP`/`TRAN`/`SUBS` basis. `denote_roundtrip` proves semantic
  soundness. `toTerm_convert_toPidgin_of_isEagerNormal` and
  `toTerm_convert_toPidgin_atomsOnly` prove exact 1:1 round-trip for eager
  normal forms without joins under lambdas (`NoJoinUnderLam`) whenever every
  variable is copyable (`∀ v, copy (.var v) = true`). Under binary joins
  without ACI quotienting, `join_under_lam_swap_example` and
  `join_under_lam_idem_example` exhibit commuting/idempotent rewrites under
  lambdas. Under `cappedAffineCopy` with `0 < w.varSucc`,
  `cappedAffineCopy_roundtrip_counterexample` shows that unfolding saturated
  combinators on any bare `var` without checking `copy (.var v)` unfolds a
  suspended `APP(DELTA, VAR (cap + 1))` to `APP(VAR (cap + 1), VAR (cap + 1))`.
  [Pidgin round-trip](../Hstar/LambdaKappa/Pidgin.lean)
- With a fixed cap that admits the affine applications of indices zero to
  one and one to two, `eager_capped_exponential` grows from `10 * k + 5`
  nodes to `4 * 2^k + 1` in a completed build. Each stage substitutes
  two small applications for two variables. The expanded output has a
  cover of just `k + 5` scoped subterms, so this example can be shared
  in linear space. [Capped exponential growth](../Hstar/LambdaKappa/EagerCappedGrowth.lean)
- The acyclic shared-heap Krivine machine `SharedMachine` provides an
  invariant shared-step cost semantics for `LambdaKappa` with deterministic
  steps (`DetStep`) and angelic `join` branching (`AngelicStep`).
  `DetSteps.denote_eq` preserves exact `H*` denotation, `AngelicSteps.denote_le`
  respects the observation order, `State.denote_join` matches binary join,
  `AngelicSteps.heap_le` and `AngelicSteps.subtermsOf` give linear heap growth
  and the subterm property, and `AngelicSteps.sharedSize_le_nodes` bounds total
  pointer-word memory after `k` steps by `(nodes t + 2) * (k + 1)`. On the
  closed `EagerCappedGrowth` benchmark family (`closedBench k`, `10 * k + 11`
  nodes), `closedBench_linear_shared_eval` evaluates to `TOP` in `7 * k + 9`
  deterministic steps and `3 * k + 4` heap cells.
  [Shared-heap Krivine machine](../Hstar/LambdaKappa/SharedMachine.lean)
- [SharedLevin](../Hstar/LambdaKappa/SharedLevin.lean) combines
  `SharedMachine` step counts with `LevinSearch.levinSearch_optimal` for both
  deterministic (`sharedDet_levinSearch_optimal`) and angelic
  (`sharedAngelic_levinSearch_optimal`) executions, giving cumulative shared
  work `≤ 4 * (T + 1) / μ t` and bilinear shared memory
  `≤ (nodes t + 2) * (T + 1)`, instantiated on `closedBench k` in
  `closedBench_sharedLevin_bound`.
- [MarginPrior](../Hstar/LambdaKappa/MarginPrior.lean) removes the abstract
  prior by pull-back of `MarginMixture.ladderMix` along the injective tree
  encoding `lkToExpr`, giving the concrete prior `lkMarginMix` on
  `LambdaKappa 0` and parameter-free bounds
  `lkMarginMix_sharedDet_levinSearch_le`,
  `lkMarginMix_sharedAngelic_levinSearch_le`, and
  `closedBench_concrete_sharedLevin_bound`.

- `denote_forkSubst` checks one-fork substitution through application,
  binary join and both binders. A traversal suspends later unpaid forks
  as beta redexes. Beneath a lambda it tests the shifted argument.
  [One-fork substitution](../Hstar/LambdaKappa/ForkSubstitution.lean)
- `FueledStep.deterministic` and `FueledStep.sound` give syntactic and
  fuel-charge uniqueness across budgets and preservation of denotation
  for the binary planner followed by an eager rebuild. Join and neutral
  application lockstep check both complexity peaks, the common result,
  cumulative charges and the right child's entry allowance after paying
  the left child's charge. Root join distribution and a beta substitution
  with a shared, non-copyable root application fork each cost one.
  `FueledStep.cost_pos_of_checkpoints` excludes a zero-charge success
  when all applications in the input are suspended or neutral and
  shifting cannot enable a denied copy. Both atoms-only and capped
  copying satisfy this shift premise. `denote_delta_self` verifies
  replacement by BOT for the duplicator's self-application.
  `capped_dropZero_enables_beta` shows that dropping an unused binder
  by raw substitution can leave a newly enabled beta redex in the build
  output. The resulting zero-charge step shrinks the term.
  [Budgeted stepping](../Hstar/LambdaKappa/FueledStep.lean)

## Open proof obligations

- Establish that every finite scoped input admits an `EagerBuild`
  output for any copy policy that admits only affine arguments. A measure
  based only on counting nonlinear binders fails. Inside two enclosing lambdas, copying the
  affine application of their variables can eliminate one nonlinear binder
  while making both enclosing binders nonlinear. This example is checked
  by `affine_beta_increases_nonlinearBinders`.
- Find upper bounds for the overall size of a capped-copy rebuild, including
  binder and application distribution over joins. The raw substitution
  equation bounds a single textual replacement. Check the capped policy at the
  actual scope of each copy decision.
- Connect the binary certificate model to a canonical flat join and a
  deterministic weak comparison procedure. The current certificates
  cover positive subsumption and negative divergence evidence.
- Account for zero-charge steps after raw index lowering, or show that
  rebuilding while lowering indices preserves the suspended-application
  invariant. Justify replacing arbitrary deterministic self-loops by
  BOT using operational non-convergence evidence. Relate the binary plan and its
  final rebuild to a reducer that rebuilds during each recursive call,
  including flat-join charging and early termination when a branch
  reaches TOP.

Run `lake test` for the generated headline statements and axiom lists,
style checks and import checks. Use `lake env leanchecker --fresh` followed
by one module name per run to replay the proofs, for example
`Hstar.LambdaKappa.EagerJoinGrowth`.
