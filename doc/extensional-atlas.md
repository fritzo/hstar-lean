# The Extensional Atlas: Complexity Theory for Large E-Graphs

## Philosophy and Motivation

Pomagma and `hstar-lean` rest on a simple, unfashionable instinct: **there is no
free lunch in automated reasoning or program synthesis, so you had better pack
lots of food.** Rather than betting that a small, clever intensional heuristic
will magically crack arbitrary synthesis and equivalence queries on the fly, we
invest in building **enormous persistent E-graphs**—extensional atlases of the
contextual observation quotient $H^*$ of the untyped nondeterministic
$\lambda$-join-calculus (`SKJ`).

A crucial architectural distinction underlies this philosophy: **the E-graph is
a persistent extensional knowledge store, not merely a standalone saturation
prover.** In practice our workflow is hybrid:

1. **Bulk saturation** populates an initial extensional atlas of low-complexity
   behaviors, congruence classes, and Horn consequences up to a scale budget.
2. **Statistical and active gap search** identifies unresolved behavioral pairs
   and high-value order gaps in the quotient
   ([active-agent.md](active-agent.md), [angelic-search.md](angelic-search.md)).
3. **Distributed workers and heterogeneous fallback provers** (distributed
   E-graph saturation workers exploring separate regions of proof space, as well
   as expensive external provers such as LLMs + Lean) close isolated high-slack
   gaps.
4. **Conflict-free merge** folds every newly certified fact back into the shared
   storage E-graph, where congruence closure and Horn propagation amplify a
   single external bridge across the entire stored atlas.

This document translates that engineering philosophy into the language of
computational complexity theory—spelling out which complexity-theoretic
hypotheses support it, which unconditional mathematical theorems in `hstar-lean`
already buttress the E-graph advantage, where the honest theoretical limits lie,
and which concrete Lean theorems we are proving next so future collaborators can
extend the program.

---

## 1. Situating the Wager in Impagliazzo's Five Worlds

It is tempting to think *"if $\mathbf{P} = \mathbf{NP}$, just enumerate stuff."*
In fact, the complexity-theoretic alignment runs in the **opposite** direction:

- In **Algorithmica** ($\mathbf{P} = \mathbf{NP}$), an on-demand polynomial-time
  algorithm eliminates most need for giant precomputed atlases—except in the
  non-constructive edge case where a fast algorithm exists but is unknown, in
  which case Levin universal search discovers it and a precomputed library
  shrinks its description length.
- In **Cryptomania** ($\mathbf{P} \neq \mathbf{NP}$, $\mathbf{NP} \not\subseteq
  \mathbf{P/poly}$, and one-way functions exist), modern meta-complexity proves
  that **no general compact shortcut exists**:
  - **Liu–Pass (2020):** One-way functions exist if and only if polynomial-time
    Kolmogorov complexity $K^t$ is mildly hard on average. Equivalently, there
    is no polynomial-time universal compression oracle for arbitrary programs.
  - **Razborov–Rudich (1994/1997, Natural Proofs):** If strong pseudorandom
    functions exist in $\mathbf{P/poly}$ (or $\mathbf{TC}^0$), no efficiently
    checkable generic property of truth tables can separate small circuits from
    uniform random functions—ruling out naive intensional heuristics as a
    universal cure.

Precisely **because** we expect to live in **Cryptomania**, we cannot replace
stored extensional knowledge with a small closed-form algorithm. Instead, our
working thesis is a **two-part wager**:

> **The Extensional Atlas Wager ("Heuristica-for-Math inside Cryptomania")**
>
> - **H1 (Ambient Cryptomania / No Free Lunch):** $\mathbf{P} \neq \mathbf{NP}$
>   and one-way functions exist, so worst-case and cryptographic instances admit
>   no polytime general solver or average-case $K^t$ compression oracle.
> - **H2 (Structured Mathematical Pocket):** Useful mathematical definitions,
>   types, and programs—drawn from critical/margin-mixture priors over `SKJ / H*`
>   rather than cryptographic PRFs—exhibit:
>   1. **Exponential behavioral degeneracy** (massive fiber collapse from raw
>      syntax to $H^*$), and
>   2. **Sparse high-slack gaps** (bulk saturation + Horn propagation resolves
>      the dense low-complexity core, leaving sparse residual bridges for
>      distributed workers and LLM+Lean fallback whose proofs are permanently
>      amortized via conflict-free merge).

---

## 2. Four Unconditional Mechanisms of the E-Graph Advantage

Even without resolving $\mathbf{P}$ vs. $\mathbf{NP}$, four quantitative
mechanisms explain why a large extensional E-graph atlas outperforms pure online
search—and why `hstar-lean` can prove concrete separation theorems for each.

### Mechanism 1: Quotient Compression (Fiber Collapse & Strict Criticality Gap)

Raw syntax wastes an exponential factor visiting distinct spellings of the same
$H^*$ behavior. An extensional E-graph collapses each behavioral fiber into one
equivalence class permanently.

- **Checked in Lean:**
  - [FiberEntropy.lean](../Hstar/Diffusion/FiberEntropy.lean) (Theorems A & B):
    every represented behavior fiber has neutral-wrapping degeneracy
    $Z_c / w(t) \ge (1 - \delta)^{-L(t)}$, yielding a **strict exponential
    criticality gap** between raw syntax ($\log 12$) and the behavioral quotient
    ($\le \log(23/2) < \log 12$).
  - [LevinCoding.lean](../Hstar/Diffusion/LevinCoding.lean): exact right-core
    fiber factorization, `2^(t.asymJCount)` same-weight `J`-commutativity
    multiplicity, and explicit represented classes with $(2^k)!$ pairwise
    distinct right-core representatives of identical leaf count and weight.
- **Checked in Lean ([Advantage.lean](../Hstar/EGraph/Advantage.lean), E1):**
  `quotient_levinWork_ratio`, `quotient_levinSearch_neutral_speedup`, and
  `quotient_levinSearch_factorial_speedup` prove that running Levin universal
  search on the behavioral quotient reduces Levin work on class $c$ by the exact
  fiber degeneracy factor $R(c) = Z_c / w^*(c)$—yielding both a universal
  $(1 - \delta)^{-L(t)}$ exponential speedup on every term and a $(2^k)! / 4$
  factorial speedup on the high-complexity right-core classes from
  `LevinCoding`.

### Mechanism 2: Compression Refresh & Sound Pruning (Escaping Intensional Traps)

Even a partial, incomplete E-graph acts as a shortcut network across syntax
space, teleporting bloated expressions to compact representatives and pruning
provably `BOT` subgoals.

- **Checked in Lean:**
  - [CompressionSeparation.lean](../Hstar/Diffusion/CompressionSeparation.lean)
    and [Compression.lean](../Hstar/Markov/Compression.lean): on a finite term
    family with discarded payloads, a local-only walk (even posterior-tilted)
    has hitting probability $\le (t + 1) 2^{-n}$, while reversible conditional
    refresh via the behavioral quotient reduces survival after $2k$ steps to
    $\le (39/40)^k$ ([compression-search.md](compression-search.md)).
  - [EGraphQuotient.lean](../Hstar/Angelic/EGraphQuotient.lean):
    `classCache_sound` certifies that partial E-graph tables soundly prune
    bottom heads in angelic search without requiring completeness.

### Mechanism 3: Conflict-Free CRDT Merge, Amortization, and Congruence Amplification

Viewing the E-graph as a **monotone extensional knowledge store** explains why
distributed saturation workers and expensive external provers (LLMs + Lean)
compose cleanly without coordination conflicts, and why a single imported
equality pays off exponentially.

- **Checked in Lean ([Atlas.lean](../Hstar/EGraph/Atlas.lean), E2 & E4):**
  `Atlas` formalizes a sound extensional E-graph atlas (positive order facts
  plus negative separations, closed under Horn/congruence `Derives`) as a
  conflict-free monotone CRDT (`merge_assoc`, `merge_comm`, `merge_idem`,
  `consistent`, `mergeList_resolves_of_mem`, `merge_synergy`).
  `hybridRunCost_eq` and `hybrid_beats_online_iff` give the exact amortized
  hybrid query cost `W_bulk + Q * c_hit + M * W_miss` across a stream of $Q$
  queries with $M$ distinct uncached classes.
- **Checked in Lean ([Advantage.lean](../Hstar/EGraph/Advantage.lean), E3):**
  `congruence_amplification_exp` and
  `congruence_amplification_extensional_concrete` prove that importing a single
  external equality (instantiated concretely with `S K K = S K S`) collapses a
  `Finset Term` of cardinality $2^n$ into one congruence class, resolving all
  $4^n$ ordered queries in `PosClosure`.

### Mechanism 4: Criticality & Shared-Step Levin Universality

Populating the atlas and running fallback search both require the right prior
and the right cost semantics: fixed subcritical sampling wastes an exponential
factor on larger targets, and raw tree substitution suffers exponential size
explosion.

- **Checked in Lean:**
  - [MarginMixture.lean](../Hstar/Diffusion/Quadratic/MarginMixture.lean) and
    [BoltzmannWork.lean](../Hstar/Diffusion/Quadratic/BoltzmannWork.lean):
    fixed subcritical grammars ($p < 1/2$) pay an exponential discovery-work
    penalty $\exp(n(1 - 2p)^2)$, whereas the subcritical margin mixture
    `ladderMix` achieves $O(\log \log n)$ excess scale cost while every
    component retains bounded entropy
    ([criticality-learning.md](criticality-learning.md)).
  - [LevinSearch.lean](../Hstar/Diffusion/Quadratic/LevinSearch.lean):
    `levinSearch_optimal` proves universal dovetailing reaches every witness
    `(x, T)` in cumulative work $\le 4(T + 1) / \mu(x)$;
    `ladderMix_levinSearch_le` and
    `levin_marginMixture_exponential_separation` lift the exponential
    margin-mixture separation to runtime-weighted Levin search across all `T`.
  - [SharedMachine.lean](../Hstar/LambdaKappa/SharedMachine.lean) and
    [SharedLevin.lean](../Hstar/LambdaKappa/SharedLevin.lean): an acyclic
    shared-heap Krivine machine gives an invariant shared-step cost semantics
    for `LambdaKappa` with exact $H^*$ soundness (`DetSteps.denote_eq`,
    `AngelicSteps.denote_le`), bilinear pointer-word memory
    `≤ (nodes t + 2) * (k + 1)`, and linear evaluation (`7 * k + 9` steps,
    `3 * k + 4` heap cells) on `closedBench k` (whose raw eager expansion has
    `4 * 2^k + 1` nodes).
- **Checked in Lean ([MarginPrior.lean](../Hstar/LambdaKappa/MarginPrior.lean), E5):**
  `lkToExpr_injective` and `lkMarginMix_tsum_le_one` construct an explicit
  subcritical margin-mixture prior directly on closed `LambdaKappa 0` terms.
  `lkMarginMix_sharedDet_levinSearch_le`,
  `lkMarginMix_sharedAngelic_levinSearch_le`, and
  `closedBench_concrete_sharedLevin_bound` give parameter-free shared-step
  Levin bounds (on `closedBench k`: `7 * k + 9` steps, `3 * k + 4` heap cells,
  and cumulative work
  `≤ (32 / 3) * (Nat.log 4 (52 * k + 46) + 3)^2 * 4^(52 * k + 46) * (7 * k + 10)`).

---

## 3. Honest Complexity-Theoretic Limits

Stating where the E-graph advantage **stops** is as important as proving where
it works:

1. **Cryptographic opacity:** Under **H1** (Cryptomania), no polynomial-size
   E-graph can invert a one-way function or distinguish a pseudorandom function
   from random (otherwise $\mathbf{NP} \subseteq \mathbf{P/poly}$ or
   $\mathbf{P/poly}$-PRFs break). On cryptographic subproblems, fiber collapse
   and compositional portals vanish.
2. **Non-uniform advice / counting bounds:** Without algebraic congruence or
   Horn compression, a purely lookup-based table resolving $M$ independent
   incompressible queries requires $\Omega(M)$ stored entries. An E-graph beats
   a raw lookup table precisely to the extent that **quotient fiber collapse**
   (Mechanism 1) and **congruence/Horn amplification** (Mechanism 3) compress
   the query domain.
3. **Extensionality vs. intensional cost:** $H^*$ equality erases step count,
   so no Scott-continuous closure in $H^*$ can separate **P** from **NP**
   (since **P** is Scott-dense in `List Bool -> Bool`). Cost must therefore be
   tracked alongside extensional behavior—as in `SharedMachine` + `SharedLevin`
   (or via syntactic ICC restrictions extending `Hstar/AffineData/Basis.lean`).

---

## 4. Roadmap of Checked Modules and Open Targets

| Target | Module | Status | Summary |
| --- | --- | --- | --- |
| Fiber gap & multiplicity | [FiberEntropy.lean](../Hstar/Diffusion/FiberEntropy.lean), [LevinCoding.lean](../Hstar/Diffusion/LevinCoding.lean) | Checked | Strict gap $\beta_c^{H^*} < \log 12$; `(2^k)!` right-core fibers |
| Refresh speedup & pruning | [CompressionSeparation.lean](../Hstar/Diffusion/CompressionSeparation.lean), [EGraphQuotient.lean](../Hstar/Angelic/EGraphQuotient.lean) | Checked | $2^{-n}$ vs. $(39/40)^k$ hitting bound; sound partial bottom cache |
| Shared-step cost & Levin | [SharedMachine.lean](../Hstar/LambdaKappa/SharedMachine.lean), [LevinSearch.lean](../Hstar/Diffusion/Quadratic/LevinSearch.lean), [SharedLevin.lean](../Hstar/LambdaKappa/SharedLevin.lean) | Checked | Bilinear shared memory, linear `closedBench` eval, universal $Kt$ optimality |
| **E2 & E4:** Atlas CRDT & amortization | [Atlas.lean](../Hstar/EGraph/Atlas.lean) | Checked | Monotone CRDT merge of sound atlases (`Atlas.consistent`, `Atlas.merge_synergy`); amortized hybrid cost (`hybridRunCost_eq`, `hybrid_beats_online_iff`) |
| **E1 & E3:** Quotient Levin & amplification | [Advantage.lean](../Hstar/EGraph/Advantage.lean) | Checked | Exact $R(c)$ quotient Levin speedup (`quotient_levinSearch_neutral_speedup`, `quotient_levinSearch_factorial_speedup`); $2^n$ congruence collapse & $4^n$ resolved pairs from 1 equality (`congruence_amplification_exp`, `congruence_amplification_extensional_concrete`) |
| **E5:** Concrete `LambdaKappa 0` prior | [MarginPrior.lean](../Hstar/LambdaKappa/MarginPrior.lean) | Checked | Explicit margin-mixture prior `lkMarginMix` on `LambdaKappa 0` (`lkMarginMix_sharedDet_levinSearch_le`, `closedBench_concrete_sharedLevin_bound`) |

### Longer-term directions for collaborators

- **Adequacy of `SharedMachine`:** Prove that a closed `LambdaKappa 0` term is
  contextually solvable in $H^*$ iff `AngelicSteps` reaches a head value,
  locking the shared-step operational cost model tightly to $H^*$.
- **Circuit complexity via shared affine DAGs:** Model Boolean circuits on
  `BOOL^n` as shared affine `LambdaKappa` DAGs with CPS witness choice
  `choose = λk. k T ⊔ k F`, connecting `Hstar/AffineData` and `JoinDegrees` to
  $\mathbf{P/poly}$ vs. $\mathbf{NP/poly}$ and monotone circuit lower bounds.
- **Clock-free ICC fragment:** Extend `Hstar/AffineData/Basis.lean` (`BCKI`)
  with stratified duplication (untyped Light/Soft Affine combinators) to study
  the extensional effect of adding `J` (`BOOL` vs. `SEMI`) without explicit
  step counters.
