# The Extensional Atlas: Complexity Theory for Large E-Graphs

## Motivation and Architecture

Mathematics itself operates as a collectively precomputed, amortized advice
structure: across generations, society invests large offline search budgets to
map low-complexity algebraic and analytical structures, uses proof as a
soundness gate so results compose without error drift, and quotients
syntactically distinct descriptions into shared abstractions whose theorems
transfer in constant time to new domains.

We apply this same principle to automated equational reasoning and program
synthesis in the untyped nondeterministic $\lambda$-join-calculus (`SKJ`) by
investing in **large persistent extensional E-graphs**—atlases of certified
equalities, inequalities, and negative separations over the contextual
observation quotient $H^*$. In the calculus, `S` distributes application,
`K` is the constant combinator, and `J` forms joins. Where human mathematics names only a sparse
skeleton of notable theorems, a persistent E-graph can densely saturate the
low-to-medium complexity shells automatically while seamlessly merging sparse
high-slack breakthroughs from external provers.

The central architectural distinction is between **an E-graph as a persistent
extensional knowledge store** and *E-graph saturation as a standalone theorem
prover*. In a hybrid reasoning workflow, the E-graph serves as a shared,
monotone database fed by multiple engines:

1. **Bulk saturation** populates an initial extensional atlas of low-complexity
   behaviors, congruence classes, and Horn consequences up to a scale budget.
2. **Statistical and active gap search** identifies unresolved behavioral pairs
   and high-value order gaps in the quotient
   ([active-agent.md](active-agent.md), [angelic-search.md](angelic-search.md)).
3. **Distributed workers and external provers**—including parallel saturation
   workers exploring distinct regions of proof space and high-cost fallback
   provers (such as interactive proof assistants or neural search)—resolve
   isolated high-slack gaps.
4. **Conflict-free merge** folds every newly certified fact back into the
   persistent atlas, where congruence closure and Horn propagation amplify each
   external lemma across all stored contexts.

This note sets out the complexity-theoretic hypotheses that motivate building
such atlases, summarizes the quantitative separation theorems checked in
`hstar-lean`, records the theoretical limits of the approach, and lists open
problems for further work.

Three companion notes study specific costs.

- [Axiom compression](axiom-compression.md) shows how to test whether
  a workload fits within 10% of the optimal node count.
- [Enumeration speedup](enumeration-speedup.md) studies how collapsing
  equivalent terms changes bottom-up search.
- [Proof complexity](proof-complexity.md) compares certificate lengths
  and the number of stored equations needed for the same queries.

---

## 1. Complexity-Theoretic Setting

The case for persistent extensional atlases rests on two complementary
hypotheses about computation and about the structure of mathematical theories
in `SKJ / H*`:

1. **No general polynomial-time shortcut (Cryptomania).**
   In Impagliazzo's taxonomy of complexity worlds, standard cryptographic
   assumptions place computation in **Cryptomania**: $\mathbf{P} \neq
   \mathbf{NP}$, $\mathbf{NP} \not\subseteq \mathbf{P/poly}$, and one-way
   functions exist. Two foundational meta-complexity results make the
   consequences concrete for automated reasoning:
   - **Equivalence of cryptography and time-bounded compression (Liu–Pass,
     2020):** One-way functions exist if and only if polynomial-time
     Kolmogorov complexity $K^t$ is mildly hard on average. Consequently, no
     polynomial-time universal compression oracle exists for arbitrary programs.
   - **Natural Proofs barrier (Razborov–Rudich, 1994/1997):** If strong
     pseudorandom functions exist in $\mathbf{P/poly}$ (or $\mathbf{TC}^0$),
     no efficiently checkable property of truth tables that holds for a large
     fraction of all Boolean functions can separate small circuits from random
     ones. Generic intensional heuristics cannot reliably detect hidden
     computational simplicity.

   Under these assumptions, general program equivalence and synthesis admit no
   compact on-demand algorithm; reducing online search cost requires amortizing
   offline work into stored advice and exploiting domain structure. (Unlike
   uncomputable $\mathbf{P/poly}$ advice, this is resource-bounded collective
   precomputation: it does not collapse worst-case $\mathbf{NP}$, but it
   collapses individual online discovery time onto structured query
   distributions.)

2. **Structured mathematical distributions inside $H^*$.**
   Physical laws, mathematical definitions, types, and useful programs are not
   cryptographic adversaries—under a Solomonoff or grammar prior, they occupy
   the low-to-medium complexity shells of `SKJ / H*` rather than pseudorandom
   function families. That structural regime exhibits two properties that make
   precomputed extensional advice unreasonably effective:
   - **Exponential behavioral degeneracy:** Vast numbers of syntactically
     distinct terms collapse to the same contextual equivalence class in $H^*$.
   - **Sparse high-slack gaps:** Bulk saturation and Horn closure resolve the
     dense low-complexity core, leaving a sparse residual set of high-slack
     bridges whose one-time proofs can be imported from external provers and
     permanently amortized via conflict-free merge.

---

## 2. Quantitative Advantages and Rewrite Architecture Checked in Lean

Five quantitative and architectural results underlying persistent extensional
E-graph atlases are formalized and kernel-checked in `hstar-lean`.

### 2.1 Quotient Compression and Levin Search Speedup

Raw syntax enumeration revisits exponentially many spellings of the same $H^*$
behavior. Quotienting terms into behavioral equivalence classes eliminates that
redundancy permanently.

- **Strict criticality gap and neutral-wrapping degeneracy**
  ([FiberEntropy.lean](../Hstar/Diffusion/FiberEntropy.lean)): For any
  normalizable combinatory grammar (`4 * G.app * G.leafWeight ≤ 1`), every
  represented behavior fiber has degeneracy ratio
  `G.fiberWeight c / G.weight t ≥ (1 - G.delta)^(-t.leafCount)`
  (`fiber_degeneracy_ratio_ge`), producing a strict exponential criticality gap
  between raw syntax ($\log 12$) and the behavioral quotient
  ($\le \log(23/2) < \log 12$, `strict_criticality_gap_uniformSize`).
- **Unconditional single-build speedup and sharpened quotient base (`11 < 12`)**
  ([BottomUp.lean](../Hstar/EGraph/BottomUp.lean)): Bottom-up E-graph
  construction using only the constant-time local `K`-redex filter `isKFree`
  (sound modulo $H^*$: `toKFree_denote`, `toKFree_leafCount_le`) retains at
  most `(11 / 2) * 11^n` classes at level `n` (`kFreeShell_card_le`) and tests
  at most `3 + (121 / 4) * L^2 * 11^L` cumulative candidate pairs through level
  `L`, compared to at least `3 * 12^L / ((L + 1) * (2 * L + 1))` raw SKJ terms
  at level `L` alone (`rawShell_card`, `rawShell_card_lower`,
  `bottomUp_kFree_single_build_speedup`). This yields an unconditional
  exponential speedup $\Omega((12 / 11)^L / L^4)$ on a single build without
  amortization or an equivalence oracle, and sharpens the proven upper bound on
  distinct $H^*$ behaviors at minimal leaf count `n + 1` to `(11 / 2) * 11^n`
  (`quotient_shell_card_le_real`).
- **Algebraic right-core multiplicity**
  ([LevinCoding.lean](../Hstar/Diffusion/LevinCoding.lean)): Independent
  `J`-commutativity yields `2^(t.asymJCount)` same-weight right-core
  representatives, and for every $k \ge 2$ there exist high-complexity classes
  (`minLeafCount ≥ k * 2^k / 4`) with at least $(2^k)!$ pairwise distinct
  right-core representatives of identical leaf count and weight
  (`exists_highComplexity_exp_rightCore_multiplicity`).
- **Quotient vs. raw Levin universal search**
  ([Advantage.lean](../Hstar/EGraph/Advantage.lean)): Comparing Levin universal
  search over the raw prior `rawPrior G` against the pushforward quotient prior
  `quotientPrior G` gives the exact work identity
  `levinWork (rawPrior G) T t = (G.fiberWeight c / G.weight t) * levinWork (quotientPrior G) T c`
  (`quotient_levinWork_ratio`). This yields a universal exponential speedup
  `cumulWork (quotientPrior G) m ≤ 4 * (1 - G.delta)^t.leafCount * levinWork (rawPrior G) T t`
  on every term (`quotient_levinSearch_neutral_speedup`), and a factorial
  speedup of at least $(2^k)! / 4$ on the high-complexity right-core classes
  across all normalizable grammars and runtimes
  (`quotient_levinSearch_factorial_speedup`).

### 2.2 Compression Refresh and Sound Partial Pruning

Even an incomplete atlas accelerates local search by mapping bloated
expressions to compact class representatives and pruning provably `BOT` heads.

- **Exponential hitting-time separation**
  ([CompressionSeparation.lean](../Hstar/Diffusion/CompressionSeparation.lean),
  [Compression.lean](../Hstar/Markov/Compression.lean),
  [compression-search.md](compression-search.md)): On a finite syntax family
  with discarded payloads, a local-only Markov walk (even under arbitrary
  posterior tilting) hits the target within $t$ steps with probability at most
  $(t + 1) 2^{-n}$, whereas reversible conditional refresh within behavioral
  classes reduces survival after $2k$ steps to at most $(39/40)^k$.
- **Sound partial caching**
  ([EGraphQuotient.lean](../Hstar/Angelic/EGraphQuotient.lean)):
  `classCache_sound` shows that partial certified equivalence tables soundly
  prune bottom heads during angelic search without requiring completeness.

### 2.3 Conflict-free merge, hybrid amortization, and congruence amplification

Modeling the E-graph as a sound monotone knowledge atlas formalizes distributed
merging, amortized multi-query cost, and the deductive leverage of imported
lemmas. A conflict-free replicated data type (CRDT) supports merging replicas
independently of merge order.

- **Monotone CRDT join-semilattice and soundness fragility**
  ([Atlas.lean](../Hstar/EGraph/Atlas.lean)): `Derives` closes certified order
  facts under reflexivity, transitivity, application monotonicity/congruence,
  `S`/`K` computation, and `J` semilattice laws (`Derives.sound`,
  `Derives.mono`, `Derives.idemp`). A sound `Atlas` (holding positive order
  facts `pos` and negative separations `neg`) merges associatively,
  commutatively, and idempotently (`merge_assoc`, `merge_comm`, `merge_idem`),
  remains conflict-free after full closure (`Atlas.consistent`), folds
  distributed worker atlases monotonically (`mergeList_resolves_of_mem`), and
  derives cross-worker consequences (`merge_synergy`). Conversely, congruence
  amplification is strictly fragile to unsound imports: adding even the single
  false inequality `J ⊑ K` (`not_denoteTerm_j_le_k`) collapses `DerivesEq` to
  the universal relation on all terms (`Derives.false_j_le_k_trivializes`).
- **Amortized multi-query hybrid cost and distributional miss-rate scaling**
  ([Atlas.lean](../Hstar/EGraph/Atlas.lean),
  [MissRate.lean](../Hstar/EGraph/MissRate.lean)): For a query stream `qs` of
  length $Q$ served by lookup (`c_hit`) with fallback proving (`W_miss`) and
  immediate merge on uncached equivalence classes, `hybridRunCost_eq` proves
  the exact total query cost `Q * c_hit + M * W_miss`, where $M$ is the number
  of distinct uncached classes encountered (`hybrid_beats_online_iff` gives the
  exact condition `W_bulk + Q * c_hit < (Q - M) * W_miss`). Over `N` i.i.d.
  queries from a finite-support distribution `p`, `expectStream_hybridRunCost_le_tail`
  and `expectStream_hybridRunCost_le_band` bound expected hybrid cost in terms
  of bulk tail probability and one-time fallback learning on a finite medium
  band (`expectedHybrid_beats_online_of_gt` gives the explicit break-even query
  volume). The exact cache-upgrade comparison below accounts for distinct
  classes learned online. The miss-rate bounds give distributional estimates
  under their respective grammar and workload hypotheses.
  Two regimes govern how miss probability scales with atlas size $S$:
  - *Subcritical regime:* Under an exponential moment bound `E[s ^ d(x)] ≤ C`
    (`s > 1`, certified in [ExpMoment.lean](../Hstar/Diffusion/Quadratic/ExpMoment.lean)),
    an atlas of depth $B$ and size `S ≤ A * b^B` achieves polynomial miss-rate
    decay `P(d(x) ≥ B) ≤ C * (S / A)^(-(log s / log b))`
    (`subcritical_missProb_le`, `subcritical_missProb_rpow_atlasSize`).
  - *Critical regime:* At exact criticality (`p = 1 / 2` on `Expr Unit Unit`),
    the Catalan shell masses telescope identically to
    `centralBinomProb n - centralBinomProb (n + 1)` (`shellMass_crit_eq_diff`),
    so the exact miss probability at depth $B$ equals `(2B).choose B / 4^B`
    (`crit_capturedMass_eq`), satisfying the two-sided Wallis bounds
    `1 / √(4B + 1) ≤ critMissProb B ≤ 1 / √(2B + 1)` (`critMissProb_bounds`).
    For an atlas of size `S ≥ b^B`, miss probability decays only
    polylogarithmically, with floor `1 / √(4 * (log S / log b) + 1)`
    (`critMissProb_ge_of_atlasSize`).
- **Exponential congruence amplification**
  ([Advantage.lean](../Hstar/EGraph/Advantage.lean)): Importing a single
  external equality `u = v` (`u ≠ v`, `denoteTerm u = denoteTerm v`) via
  `Atlas.ofEq` collapses a `Finset Term` of cardinality $2^n$ into one
  congruence class, simultaneously resolving all $4^n$ ordered equality queries
  in `PosClosure` (`congruence_amplification_exp`), instantiated concretely
  with the extensional identity `S K K = S K S`
  (`congruence_amplification_extensional_concrete`).

#### When a larger initial atlas pays off

Suppose the initial caches are nested and share a class key and a fallback
proving cost \(W\). Write \(\Delta B\) for the additional build cost, \(Q\)
for the number of queries, \(c_1,c_2\) for the lookup charges, and \(M\)
for the number of added classes. If \(D\) distinct added classes are
queried, the upgrade wins exactly when
\(\Delta B+Q(c_2-c_1)<WD\). The model retains each newly proved class after
its first miss. If lookup charges are equal, \(\Delta B\ge WM\) precludes
a strict win for one shared fallback cache at every query volume.
[Atlas.lean](../Hstar/EGraph/Atlas.lean)

- **Cheaper bulk saturation.** Equal lookup costs require the average build
  cost per added class to be below one fallback's cost. The actual queried
  fraction must also be large enough that \(WD\) covers the premium.
  `expected_hybrid_upgrade_cost_sub` computes the exact expected difference
  for queries drawn independently from the same distribution, using the
  probability that each added class appears at least once.
  [Occupancy.lean](../Hstar/EGraph/Occupancy.lean)
- **One initial atlas, private fallback caches.** With a shared build paid
  once, sum the distinct added classes encountered separately by each
  worker. The same class can save one fallback for each worker that would
  prove it independently. A common online fallback cache charges once
  across the combined stream. These comparisons follow by applying the
  same cost identity to each private cache or to the combined stream.
  [Atlas.lean](../Hstar/EGraph/Atlas.lean)
- **Recurring enumeration savings.** If each query pays search cost \(S_1\)
  with the smaller graph and \(S_2<S_1\) with the larger one, including any
  effects of online learning, the upgrade wins for
  \(Q>\Delta B/(S_1-S_2)\) in the fixed per-query cost model. Enumeration
  bounds count candidates, while per-query visit, lookup, and fallback
  costs determine the return on the build. [Atlas.lean](../Hstar/EGraph/Atlas.lean)

### 2.4 Criticality and Shared-Step Levin Universality

Effective enumeration and fallback search require both a near-critical prior
(avoiding exponential coding redundancy on large terms) and an invariant
shared-step cost semantics (avoiding substitution size explosion).

- **Subcritical margin-mixture universality**
  ([MarginMixture.lean](../Hstar/Diffusion/Quadratic/MarginMixture.lean),
  [BoltzmannWork.lean](../Hstar/Diffusion/Quadratic/BoltzmannWork.lean),
  [criticality-learning.md](criticality-learning.md)): Fixed subcritical
  binary PCFGs ($p < 1/2$) suffer an exponential discovery-work penalty
  $\exp(n(1 - 2p)^2)$, while the geometric margin mixture `ladderMix` retains
  bounded entropy in every component and pays only $O(\log \log n)$ excess
  scale cost across all scales.
- **Levin universal dovetailing**
  ([LevinSearch.lean](../Hstar/Diffusion/Quadratic/LevinSearch.lean)):
  `levinSearch_optimal` proves that phase-doubling dovetailing reaches every
  witness $(x, T)$ with $\mu(x) > 0$ in cumulative work $\le 4(T + 1) / \mu(x)$
  (`phaseWork_le`, `cumulWork_le`). On `ladderMix`, `ladderMix_levinSearch_le`
  achieves cumulative work
  $\le \frac{32}{3} (\lfloor \log_4 n \rfloor + 3)^2 \cdot 4^n \cdot (T + 1)$,
  exponentially beating every fixed subcritical PCFG across all runtimes $T$
  (`subcritical_levinWork_ge_exp`, `levin_marginMixture_exponential_separation`).
- **Invariant shared-heap evaluation and concrete `LambdaKappa 0` prior**
  ([SharedMachine.lean](../Hstar/LambdaKappa/SharedMachine.lean),
  [SharedLevin.lean](../Hstar/LambdaKappa/SharedLevin.lean),
  [MarginPrior.lean](../Hstar/LambdaKappa/MarginPrior.lean),
  [eager-affine.md](eager-affine.md)): The acyclic shared-heap Krivine machine
  preserves exact $H^*$ denotation on deterministic traces
  (`DetSteps.denote_eq`), respects the observation order on angelic `join`
  traces (`AngelicSteps.denote_le`), and bounds pointer-word memory bilinearly
  by `(nodes t + 2) * (k + 1)` (`AngelicSteps.sharedSize_le_nodes`). Pulling
  `ladderMix` back along the injective tree encoding `lkToExpr`
  (`lkToExpr_injective`) gives the concrete sub-probability prior `lkMarginMix`
  on closed `LambdaKappa 0` terms (`lkMarginMix_tsum_le_one`), yielding
  parameter-free shared-step Levin bounds (`lkMarginMix_sharedDet_levinSearch_le`,
  `lkMarginMix_sharedAngelic_levinSearch_le`). On `closedBench k` (whose raw
  eager expansion in
  [EagerCappedGrowth.lean](../Hstar/LambdaKappa/EagerCappedGrowth.lean) has
  $4 \cdot 2^k + 1$ nodes), `closedBench_concrete_sharedLevin_bound` achieves
  `7 * k + 9` shared steps, `3 * k + 4` heap cells, and cumulative work
  $\le \frac{32}{3} (\lfloor \log_4(52k + 46) \rfloor + 3)^2 \cdot 4^{52k + 46} \cdot (7k + 10)$.

### 2.5 Two-Layer Distillation: Cost-Blind Canonicalization vs. Cost-Safe Shortcuts

Because contextual $H^*$ equality ignores evaluation time, distilling rewrite
rules from an extensional E-graph requires separating **cost-blind extensional
canonicalization** (for equality lookup, deduplication, and proof search) from
**cost-preserving runtime rewriting** (for evaluation without asymptotic
regression):

- **Exponential cost-destruction obstruction**
  ([CostSafe.lean](../Hstar/EGraph/CostSafe.lean)): `cost_regression_exponential`
  constructs an explicit family of closed `LambdaKappa 0` pairs
  `(fastTop k, slowTop k)` that are extensionally equal in $H^*$ (both denote
  `TOP`) with `nodes (slowTop k) < nodes (fastTop k)`, yet `fastTop k` halts in
  `2` deterministic `SharedMachine` steps while every halted run of `slowTop k`
  takes exactly `slowSteps k ≥ 2^k` steps. Size-reducing extensional rewriting
  therefore cannot preserve operational time complexity.
- **Layer 1 — Canonical ground Knuth–Bendix distillation**
  ([Distill.lean](../Hstar/EGraph/Distill.lean)): For any finite sound
  congruence-closed E-graph over `m` classes and the decidable
  weight-lexicographic simplification order `termLt` (`termLt_wf`), `m`
  bottom-up relaxation passes (`extractMin`) compute the exact unique
  `termLt`-minimal representative of every reachable class (`extractMin_exact`),
  automatically subterm-closed (`extractMin_subterm_closed`). Emitting one
  binary rule `app ta tb → tc` per non-canonical E-node (`distillRules`) yields
  a sound, functional, interreduced ground rewrite system with zero critical
  pairs (`distillRules_sound`, `distillRules_interreduced`). A single bottom-up
  pass (`canonBottomUp`) maps every represented term to its class canonical form
  (`canonBottomUp_eq_extractMin`) and is globally sound and idempotent
  (`canonBottomUp_sound`, `canonBottomUp_idem`); arbitrary-order rewriting is
  strongly normalizing, confluent, and has unique normal forms
  (`distill_terminates`, `distill_confluent`, `distill_unique_nf`); and
  sequential installation into a strict single-value hash-cons table succeeds in
  any order with zero collisions (`loadRulesSeq_distill_eq`). An explicit
  linear-size E-graph (`dagEGraph n`, `n + 5` E-nodes) represents `2^(n + 1)`
  syntactically distinct terms collapsed to one canonical form in a single pass
  (`egraph_dag_compression`).
- **Layer 2 — Certified forward shortcuts and conflict-free rule loading**
  ([CostSafe.lean](../Hstar/EGraph/CostSafe.lean)): In `SharedMachine`,
  replacing a state by any certified forward `DetSteps d` successor strictly
  reduces remaining steps to halting by `d` (`shortcut_saves_steps`), regardless
  of syntactic size growth. Abstractly, augmenting any transition relation `R`
  with certified forward shortcuts `C ⊆ R^+` is unconditionally
  cycle-conservative (`cycle_conservative_of_forward_shortcuts`) and preserves
  strong normalization (`acc_union_of_forward_shortcuts`); by contrast, a sound
  strictly size-decreasing non-shortcut fact can introduce a 2-cycle when `R`
  expands (`size_decreasing_fact_breaks_cycle_conservativity`). For sequential
  single-value loading of size-increasing shortcuts, the required ordering
  depends on whether parsing interns uncached subterms:
  - Under a pure rule table (`loadRulesSeq`), topological `LoadSafeOrder`
    guarantees zero collisions (`loadRulesSeq_of_loadSafeOrder`), whereas
    reversing the load order fails (`loadRulesSeq_order_matters`).
  - Under a hash-consing interning loader (`internBottomUp`,
    `loadRulesHashCons`), premature interning flips that order behavior
    (`loadRulesHashCons_premature_intern_fails`); mutation-free, conflict-free
    one-pass installation is guaranteed by bidirectional subterm-disjointness
    (`HashConsSafe`, `loadRulesHashCons_of_hashConsSafe`), which composes
    cleanly when appending shortcuts to a base table (`hashConsSafe_append`).
- **Combined schematic + ground completion, induced unary rules, and budgeted prefixes**
  ([KnuthBendix.lean](../Hstar/EGraph/KnuthBendix.lean)): Pairing a strictly
  `termLt`-decreasing schematic rewrite system (`SchematicSystem`, instantiated
  by contextual `K x y → x` via `kSchematic`) with a finite saturated E-graph's
  distilled rules (`KBStep`) is sound, strongly normalizing (`kb_terminates`),
  free of `R`-inside-`D` proper-subterm overlaps (`distillRules_R_irreducible`),
  and joinable on root overlaps (`kb_root_overlap_joinable`). However,
  saturation alone does not imply confluence (`kb_kSchematic_not_confluent`)
  because `K`-headed ground rules `K a → c` create reverse proper-subterm
  overlaps `c y ↔ a` inside `K x y → x`. Restoring confluence works either by
  omitting `K`-headed ground rules (`kbNoK_confluent`) or—strictly stronger—by
  completing every orientable overlap (`termLt a (app c s)`, equivalent to
  uniform `termLt`-decrease via `forall_termLt_app_iff`) with an induced unary
  rule `app c y → a` (`InducedUnaryStep`) under `KCancellative G`: pruning all
  ground rules covered at the root by `kSchematic` or `InducedUnaryStep` leaves
  the one-step rewrite relation unchanged (`kbPrunedStep_iff_kbCompletedStep`)
  while preserving full Church–Rosser confluence and unique normal forms
  (`kbCompleted_confluent`, `kbPruned_confluent`). Finally, truncating `G` to
  any `termLt`-downward-closed prefix `termLe r B` (`prefixSubgraph`) preserves
  exact representatives (`extractMin_prefixSubgraph_eq`), bottom-up
  canonicalization on prefix-represented terms (`canonBottomUp_prefixSubgraph_eq`),
  `kSchematic`-saturation (`prefixSubgraph_kSchematic_saturated`),
  `K`-cancellativity (`prefixSubgraph_kCancellative`), and full pruned
  confluence (`kbPruned_prefixSubgraph_confluent`).
- **Flattened $n$-ary `JOIN` subsumption pruning**
  ([Subsumption.lean](../Hstar/EGraph/Subsumption.lean)): Binary-only `join2`
  checks miss subsumptions such as `a ⊑ c` in `{a, b, c}` whenever `(a, b)` and
  `(a ⊔ b, c)` are incomparable (`binary_join_misses_subsumption`). Pairwise
  pruning `pruneSubsumed` over a certified transitive preorder
  (`SubsumptionOracle`) preserves exact $H^*$ denotation
  (`denoteJoin_pruneSubsumed`), outputs a unique maximal antichain
  (`pruneSubsumed_antichain`), is idempotent and confluent across arbitrary
  union groupings (`pruneSubsumed_idem`, `pruneSubsumed_union_both`), and
  strictly lowers branching width whenever a subsumed branch occurs
  (`pruneSubsumed_card_lt`); without transitivity, unclosed equivalence cycles
  can empty a join (`non_transitive_filter_empties_join`).

---

### 2.6 What size alone guarantees for enumeration

The checked horizon comparisons use a fixed smaller graph. With a fixed
distance past the larger cache's coverage, a larger graph satisfying
the coverage, rule-weight, and compaction hypotheses gives any prescribed
candidate-count factor at arbitrarily large search cutoffs
(`horizon_fixed_overshoot_speedup`). With exact merges on a fixed finite
ball determined by the smaller graph, a positive savings fraction persists
along arbitrarily large cutoffs at twice the larger cache's coverage
radius (`horizon_twice_cache_positive_saving`).
[KBEntropyGap.lean](../Hstar/EGraph/KBEntropyGap.lean)

The legacy factor-of-two result `horizon_two_x_speedup` is a conditional
toy-model bound. Its two-sided pure exponential growth band is impossible
for the contextual quotient \(H^*\). The quotient series converges at the
critical exponent, where its normalized cumulative count tends to zero.
[HorizonSpeedup.lean](../Hstar/EGraph/HorizonSpeedup.lean) · [QuotientZeta.lean](../Hstar/Diffusion/QuotientZeta.lean)

`re_div_exponential_separation` gives a different kind of guarantee.
Every sound recursively enumerable equivalence relation leaves exponentially
many literal applications of the convergence tester `DIV` in distinct
relation classes at linear leaf count, even though they all denote the
same divergent behavior. This is a within-fiber lower bound on effective
deduplication. The whole-quotient comparison `bstar_lt_bJoinExtremeKB`
gives a strict base-rate gap for contextual \(K\) reduction with the
literal \(J\,\mathrm{BOT}\,x\) and \(J\,\mathrm{TOP}\,x\) simplifications
and a finite graph's distilled rules. [DivObstruction.lean](../Hstar/EGraph/DivObstruction.lean) · [KBEntropyGap.lean](../Hstar/EGraph/KBEntropyGap.lean)

## 3. Theoretical Limits

Three hard boundaries constrain what an extensional E-graph can achieve:

1. **Cryptographic opacity:** Under Cryptomania, no polynomial-size E-graph
   can invert a one-way function or distinguish a pseudorandom function from
   uniform random (otherwise $\mathbf{NP} \subseteq \mathbf{P/poly}$ or
   $\mathbf{P/poly}$-PRFs break). On cryptographic instances, both fiber
   collapse and compositional shortcuts vanish.
2. **Lookup and advice lower bounds:** Without algebraic congruence or Horn
   compression, a lookup table resolving $M$ independent incompressible queries
   requires $\Omega(M)$ stored entries. An E-graph improves on naive caching
   strictly in proportion to quotient fiber collapse (Section 2.1) and
   congruence/Horn amplification (Section 2.3).
3. **Extensionality erases step count:** Contextual $H^*$ equality ignores
   evaluation time, and **P** is Scott-dense in `List Bool -> Bool` because
   every finite partial lookup table is polynomial-time. Consequently, no
   Scott-continuous closure in $H^*$ can separate **P** from **NP**. Time
   complexity must be tracked alongside extensional behavior—either via an
   invariant operational semantics (`SharedMachine`) or via syntactic resource
   restrictions.

---

## 4. Checked Modules and Open Directions

| Area | Modules | Key theorems |
| --- | --- | --- |
| Fiber gap, bottom-up build & multiplicity | [FiberEntropy.lean](../Hstar/Diffusion/FiberEntropy.lean), [BottomUp.lean](../Hstar/EGraph/BottomUp.lean), [LevinCoding.lean](../Hstar/Diffusion/LevinCoding.lean) | `fiber_degeneracy_ratio_ge`, `bottomUp_kFree_single_build_speedup`, `quotient_shell_card_le_real`, `exists_highComplexity_exp_rightCore_multiplicity` |
| Refresh speedup & pruning | [CompressionSeparation.lean](../Hstar/Diffusion/CompressionSeparation.lean), [EGraphQuotient.lean](../Hstar/Angelic/EGraphQuotient.lean) | Exponential hitting-time separation, `classCache_sound` |
| Atlas CRDT, amortization & miss scaling | [Atlas.lean](../Hstar/EGraph/Atlas.lean), [MissRate.lean](../Hstar/EGraph/MissRate.lean) | `Derives.sound`, `Atlas.consistent`, `Atlas.merge_synergy`, `hybridRunCost_eq`, `subcritical_missProb_rpow_atlasSize`, `critMissProb_bounds`, `critMissProb_ge_of_atlasSize` |
| Quotient Levin & congruence | [Advantage.lean](../Hstar/EGraph/Advantage.lean) | `quotient_levinSearch_neutral_speedup`, `quotient_levinSearch_factorial_speedup`, `congruence_amplification_extensional_concrete` |
| Shared-step cost & concrete Levin | [SharedMachine.lean](../Hstar/LambdaKappa/SharedMachine.lean), [LevinSearch.lean](../Hstar/Diffusion/Quadratic/LevinSearch.lean), [SharedLevin.lean](../Hstar/LambdaKappa/SharedLevin.lean), [MarginPrior.lean](../Hstar/LambdaKappa/MarginPrior.lean) | `AngelicSteps.sharedSize_le_nodes`, `levinSearch_optimal`, `levin_marginMixture_exponential_separation`, `closedBench_concrete_sharedLevin_bound` |
| Two-layer distillation, schematic + ground KB completion, cost-safe shortcuts & join pruning | [Distill.lean](../Hstar/EGraph/Distill.lean), [KnuthBendix.lean](../Hstar/EGraph/KnuthBendix.lean), [CostSafe.lean](../Hstar/EGraph/CostSafe.lean), [Subsumption.lean](../Hstar/EGraph/Subsumption.lean) | `extractMin_exact`, `distill_confluent`, `loadRulesSeq_distill_eq`, `kb_kSchematic_not_confluent`, `kbPrunedStep_iff_kbCompletedStep`, `kbPruned_confluent`, `extractMin_prefixSubgraph_eq`, `kbPruned_prefixSubgraph_confluent`, `cost_regression_exponential`, `cycle_conservative_of_forward_shortcuts`, `loadRulesSeq_of_loadSafeOrder`, `loadRulesHashCons_of_hashConsSafe`, `loadRulesHashCons_premature_intern_fails`, `pruneSubsumed_union_both`, `binary_join_misses_subsumption` |

### Empirical scaling at practical atlas sizes

At \(10^5\)–\(10^8\) stored classes, three inputs need measurement for the
architecture and workload under test.

- **Shell growth and coverage.** Record new and cumulative classes by leaf
  count and count actual irreducible candidates. Compare at the same
  cutoffs within and beyond coverage.
- **Hits and fallback reuse.** Record both the hit rate and distinct
  added classes reached. Compare cold and learned streams and measure
  duplication of fallback work across private and shared caches.
- **Build versus fallback cost.** Measure incremental saturation per added
  class, online proving per avoided miss, and lookup and maintenance costs
  in the same units. Compare the observed cost differences with the break-even
  conditions, including recurring per-query savings after fallback learning.

The size range is a measurement target. The horizon, separation, and
amortization theorems provide the comparisons to test at that scale.
[Enumeration and measurement notes](enumeration-speedup.md#measurements-at-practical-atlas-sizes)

### Open directions

- **Adequacy of `SharedMachine`:** Prove that a closed `LambdaKappa 0` term is
  contextually solvable in $H^*$ if and only if `AngelicSteps` reaches a head
  value, tying shared-step operational cost directly to $H^*$ solvability.
- **Circuit complexity via shared affine DAGs:** Model Boolean circuits on
  `BOOL^n` as shared affine `LambdaKappa` DAGs with CPS witness choice
  `choose = λk. k T ⊔ k F`, connecting [AffineData](../Hstar/AffineData.lean)
  and [JoinDegrees](join-degrees.md) to $\mathbf{P/poly}$ vs.
  $\mathbf{NP/poly}$ and monotone lower bounds.
- **Clock-free implicit computational complexity:** Extend the `BCKI` affine
  basis in [Basis.lean](../Hstar/AffineData/Basis.lean) with depth-stratified
  duplication (untyped Light/Soft Affine combinators) to characterize
  polynomial time syntactically and study the extensional effect of adding `J`
  (`BOOL` vs. `SEMI`) without explicit step counters.
