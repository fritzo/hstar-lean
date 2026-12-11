# Eager affine reduction

This development uses the finite scoped syntax `LambdaKappa n`, where `n`
counts the available free indices. The syntax has lambda binders, constant
function binders (kappa), application, binary join, TOP (greatest behavior)
and BOT (least behavior). The meaning of an open term is
`LambdaKappa.denote env t` in the concrete contextual observation quotient,
where `env` assigns a behavior to each free index.

## Checked contracts

- [Metadata](../Hstar/LambdaKappa/Metadata.lean) defines occurrence counts,
  materialization affinity, normality, head normality and weighted
  complexity. `isAffine_eq_true` reflects the proposition `IsAffine` into a
  Boolean test. Affinity is hereditary, excludes binary joins and requires
  each variable to occur at most once in each subtree.
- [Local rules](../Hstar/LambdaKappa/Eager.lean) proves `EagerStep.sound` for
  every copy policy and environment. `WeakLE.sound` verifies positive
  subsumption certificates. `HeadWitness.nonbottom` verifies negative
  divergence certificates by assigning TOP to all free variables.
  `isConst_discards` gives independence of the next argument. For example,
  the kappa binder around the identity returns the identity at every
  argument, and the result differs from the original binder.
- [Constructors](../Hstar/LambdaKappa/EagerConstructors.lean) implements
  eager binder construction, binary join simplification at TOP and BOT,
  and certified root application selection. `EagerBuild.sound` checks
  finite bottom-up rebuild derivations using these operations. Associativity,
  commutativity and subsumption of joins are separate local certificates.
- [Size](../Hstar/LambdaKappa/EagerSize.lean) proves that raw substitution
  adds exactly `k * (s - 1)` nodes, where `k` is the number of substituted
  occurrences and `s` is the argument's node count. When each constructor
  costs at least one, a cap `C` on argument complexity bounds this increase
  by `k * (C - 1)`. Index successors can increase complexity without
  changing affinity or the number of nodes. Binary join distribution can
  grow a term even when copying only one-node arguments.
- [Growth](../Hstar/LambdaKappa/EagerGrowth.lean) certifies a guarded trace
  with input size `8 * k + 10` and output size `6 * 2^(k + 1) - 4`.
  The source contains a suspended chain of duplicators. Replacing the
  shared free variable with closed identity makes the first pair of copies
  affine. Each subsequent application packages two copies of the previous
  result behind a fresh lambda.

## Open proof obligations

- Establish totality of recursive eager construction for copy policies
  contained in materialization affinity. A measure based only on counting
  nonlinear binders fails. Inside two enclosing lambdas, copying the
  affine application of their variables can eliminate one nonlinear binder
  while making both enclosing binders nonlinear. This example is checked
  by `affine_beta_increases_nonlinearBinders`.
- Account for the overall size of a recursive rebuild, including binder
  and application distribution over joins. The raw substitution equation
  bounds a single textual replacement. The capped policy must be checked
  at the actual scope of each copy decision.
- Connect the binary certificate model to a canonical flat join and a
  deterministic weak comparison procedure. The current certificates
  cover positive subsumption and negative divergence evidence.

Rebuild and replay the checked results with `lake test` and
`lake env leanchecker --fresh Hstar.LambdaKappa.EagerGrowth`. The generated
headline checks also pin the theorem statements and their axiom lists.
