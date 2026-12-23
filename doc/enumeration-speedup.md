# Enumerative Program Synthesis Speedup from Larger E-Graphs

[How much theory buys a compact program repository?](axiom-compression.md) asks
how much theory is needed to keep an E-graph within 10% of optimal compaction.
This note records the **converse**: why investing in ever-larger, near-optimal
E-graphs pays off dramatically in **enumerative program synthesis**, together
with the checked Lean bounds and their hypotheses.

When searching for a program meeting a specification by enumerating closed SKJ
terms up to complexity $C$, an E-graph (paired with a Knuth–Bendix rewrite
system distilled from it) deduplicates semantically equivalent candidates
before evaluation. In SKJ, S distributes its argument, K returns its first argument, and J joins alternatives.
The initial milestones below are formalized with zero `sorry`
and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Confluence boundary & harmonic ceiling**
   ([KnuthBendix.lean](../Hstar/EGraph/KnuthBendix.lean),
   [HarmonicCeiling.lean](../Hstar/EGraph/HarmonicCeiling.lean)):
   Refutes the naive confluence claim for `KBStep kSchematic G` via a 5-class
   `S K = K (S K K)` counterexample, repairs confluence unconditionally via
   `distillNoK` (`KBNoKStep G`), and proves the harmonic-series ceiling showing
   asymptotic base decay alone cannot sustain a constant factor drop at linear
   $C = cN$.
2. **Linear-$C$ horizon deduplication speedup**
   ([HorizonSpeedup.lean](../Hstar/EGraph/HorizonSpeedup.lean)):
   Proves an $\Omega(d_1)$ (hence $\ge 2\times$) marginal speedup at horizon
   $C = d_1 + \Delta$ under exponential cumulative class growth and 10%
   compaction. The actual quotient fails the pure exponential growth assumption,
   as the critical-boundary result below shows.
3. **`DIV(x)` exponential separation & halting-memorization obstruction**
   ([DivObstruction.lean](../Hstar/EGraph/DivObstruction.lean)):
   Proves an **unconditional** $\Omega(2^N)$ separation at linear complexity
   $C = A N + B + L_{\mathrm{div}} = \Theta(N)$ on `DIV`-wrapped shells
   (requiring neither saturation nor smoothness), and proves that every sound
   recursively enumerable rewrite or Horn system splits divergent `DIV x` terms into infinitely many
   equivalence classes.
4. **Strict KB base-rate gap ($b_{\mathrm{KB}}(G) > b_*$) & positive density of
   undecided `DIV(x)` terms**
   ([KBEntropyGap.lean](../Hstar/EGraph/KBEntropyGap.lean)):
   Proves unconditionally for every finite sound congruence-closed E-graph `G`
   that $\beta_c^{H^*} < \beta_{\mathrm{KB}}(G) \le \ln 11$ (strictly
   $b_* < b_{\mathrm{KB}}(G)$), and that undecided `DIV x` normal forms beat
   $b_*$, have strictly positive PCFG mass under every normalizable grammar,
   and achieve strictly positive unweighted upper density.

## Target 1: KB confluence, harmonic ceiling, and horizon deduplication

### Confluence counterexample and `distillNoK` repair

In [Hstar/EGraph/KnuthBendix.lean](../Hstar/EGraph/KnuthBendix.lean):

- **`kb_kSchematic_not_confluent` (refutation of naive confluence):**
  `distillRules_R_irreducible` rules out `R`-steps inside proper subterms of
  `distillRules G`, but does **not** rule out distilled rules overlapping the
  proper subterm `K a` of `K a y -> a`. Because `S K = K (S K K)` in `H*` and
  `termWeight (S K) = 2 < 4 = termWeight (K (S K K))`, the 5-class sound
  congruence-closed E-graph `nonConfluentCounterexampleGraph` satisfies
  `EGraphSaturated G kSchematic` (`nonConfluentCounterexampleGraph_saturated`),
  yet `K (S K K) J` reduces in one step to two distinct `KBStep kSchematic G`
  normal forms: `S K K` and `(S K) J`.
- **`kbNoK_confluent` & `kbNoK_unique_nf`:**
  Filtering `K`-headed ground rules (`distillNoKRules G`, `distillNoKLookup G`)
  eliminates all ground-inside-`KRuleStep` overlaps while keeping every root
  overlap `app (app K a) x -> tc` equal to `a = tc` in zero steps. By Newman's
  lemma (`newman_confluent`), `KBNoKStep G` is confluent with unique normal
  forms for **every** `kSchematic`-saturated finite E-graph `G`.
- **`kb_kSchematic_confluent_of_noKHead`:**
  When `∀ a, distillLookup G .k a = none`, full `KBStep kSchematic G` is
  confluent.
- **`kbIrreducible_represented_card_le`:**
  Even without confluence or saturation, every `KBStep R G`-irreducible term
  represented in `G` equals `extractMin G c` (`eq_extractMin_of_kbIrreducible_represents`),
  so at most `m` irreducible terms can be represented in an `m`-class E-graph.

### Harmonic-series ceiling

In [Hstar/EGraph/HarmonicCeiling.lean](../Hstar/EGraph/HarmonicCeiling.lean):

- **`harmonic_ceiling_finite`:** For any `b : ℕ → ℝ` bounded below by
  `bStar > 0`, `c > 0`, `r > 1`, if `(b (N₀ + k) / b (N₀ + k + 1)) ^ (c * (N₀ + k + 1)) ≥ r`
  for all `k < M`, then `(log r / c) * ∑_{k < M} 1 / (N₀ + k + 1) ≤ log (b N₀ / bStar)`.
- **`harmonic_ceiling_not_eventually`:** By divergence of the harmonic series,
  no such sequence can sustain `r ≤ (b N / b (N + 1)) ^ (c * (N + 1))` for all
  `N ≥ N₀`.

### Linear-$C$ horizon deduplication theorem

In [Hstar/EGraph/HorizonSpeedup.lean](../Hstar/EGraph/HorizonSpeedup.lean):

- **`sum_nonK_weighted_lower`:** Since every `K`-application canonical rep
  `.app .k a` of leaf count `i` extracts a canonical child `a` of leaf count
  `i - 1`, summation by parts gives
  `(1 - b⁻¹)^2 * ∑_{k < M} N(k) b⁻¹^k ≤ ∑_{i ≤ M} n_nonK(i) b⁻¹^i`
  with **no** shell-smoothness assumption.
- **`horizon_convolution_speedup` & `horizon_two_x_speedup`:**
  Under exponential cumulative growth `c₁ * b^k ≤ cumClassCount k ≤ c₂ * b^k`
  (`1 < b`), for sound E-graphs `G₁` covering `≤ d₁` (saturated under
  `kSchematic`, max distilled-rule LHS weight `≤ d₁`, within 10% of optimal on
  covered shells) and `G₂` covering `d₂ = d₁ + Δ` within 10% of optimal
  (`m₂ ≤ (11 / 10) * cumClassCount d₂`) where `c₁ - (11 / 10) * c₂ * b⁻¹^Δ ≥ 0`,
  `KBStep kSchematic G₁` visits $\Omega(d_1) \cdot b^{d_2}$ normal forms in
  `kbBall kSchematic G₁ d₂`, while `G₂` visits at most `(11 / 10) * c₂ * b^{d_2}`
  — yielding a sustained $\ge 2\times$ (in fact $\Omega(d_1)$) marginal speedup.
- **`rawShell_convolution_ratio_one` (Catalan caveat):**
  On Catalan-like tree counts (`rawShell`), single-shell convolution has exact
  ratio `1` rather than $\Omega(d)$, explaining why an $\Omega(d)$ single-shell
  blowup on full shells depends on stronger growth than the exponential
  rate alone gives. The pure exponential band in the theorem fails for the
  actual quotient. See the critical-boundary result below.

## Target 2: The `DIV(x)` halting-memorization lever

In [Hstar/EGraph/DivObstruction.lean](../Hstar/EGraph/DivObstruction.lean):

- **Goal A (`div_shell_exp_separation`, `div_shell_linear_complexity_separation`):**
  For *any* sound congruence-closed `G : FiniteEGraph m` (no saturation or
  max-rule-weight assumption), let `d` be a `KBStep kSchematic G`-normal form
  of `Term.div` (`isKApp_eq_false_of_denote_div`). Every behavior in
  `cumClassFinset d_N` outside `Set.range G.interp` yields a distinct
  irreducible `.app d x` in `kbBall kSchematic G (d_N + Term.div.leafCount)`,
  giving `cumClassCount d_N - m` pairwise-distinct normal forms collapsed to at
  most `2` semantic classes (`BOT` and `TOP`). Using
  `tendsto_log_cumClassCount_div` (`betaCritHstar > 0`), there exist fixed
  `A ≥ 1, B` such that for every `N` and every `G` with `m ≤ 2^N`, at linear
  complexity `C = A * N + B + Term.div.leafCount`, `KBStep kSchematic G` leaves
  at least `2^N` distinct `DIV`-wrapped normal forms representing at most `2`
  behaviors.
- **Goal B (`no_re_div_collapse_finite`, `infinite_eqv_classes_div_bot`, `no_computable_div_decider`):**
  Using `PartrecCompiler.exists_universal` and `ComputablePred.halting_problem_not_re`,
  no sound RE equivalence relation on closed terms can merge divergent
  `DIV (haltTerm U c)` terms into any finite set `M` of normal forms; every
  sound RE rewrite/Horn system splits the single semantic class `BOT` on
  `DIV`-terms into infinitely many equivalence classes, and no computable
  predicate decides `denoteTerm (.app .div t) = TOP`.

## Target 3: Strict base-rate gap ($b_{\mathrm{KB}}(G) > b_*$) and positive density of undecided `DIV(x)`

In [Hstar/EGraph/KBEntropyGap.lean](../Hstar/EGraph/KBEntropyGap.lean):

- **Unrepresented identity wrapper (`sk_termLt_minimal`, `exists_unrepresented_id_gadget`):**
  `.app .s .k` is globally `termLt`-minimal in its `H*` equivalence class, so
  for any unrepresented `KBStep kSchematic G`-normal form `t₀`,
  `e := .app (.app .s .k) t₀` denotes `I`, is `KBStep kSchematic G`-irreducible,
  is unrepresented in `G`, and satisfies `isKApp e = false`.
- **Fiber-preserving `KB`-irreducible leaf wrapping (`applyIWrappers_kbIrreducible`, `summable_quotientZeta_boosted_of_kbZeta`):**
  Independently wrapping every leaf of a minimal-leaf-count `KBStep kSchematic G`
  representative of each `c : RepresentedBehavior` with arbitrary counts of `e`
  preserves denotation, preserves `KBIrreducible kSchematic G`, and is globally
  injective.
- **Strict base-rate gap (`betaCritHstar_lt_betaKB`, `bstar_lt_bKB`):**
  For *every* finite sound congruence-closed E-graph `G : FiniteEGraph m`,
  `betaCritHstar < betaKB G ≤ Real.log 11`, hence strictly
  `Real.exp betaCritHstar < Real.exp (betaKB G)`.
- **Undecided `DIV(x)` density & base $> b_*$:**
  - `undecided_div_beats_bstar`: For every `β ∈ (betaCritHstar, betaKB G)` and
    every `C`, `C * exp (β * L) < (undecidedDivBall G d L).card` for infinitely
    many `L`.
  - `undecided_div_pcfg_pos_mass`: Under every normalizable `W : GrammarWeights`,
    undecided `DIV x` normal forms carry strictly positive mass.
  - `undecided_div_upper_density_pos`: On unweighted size balls `≤ L`,
    undecided `DIV x` normal forms achieve density at least
    `(1 / 2) * 12⁻¹ ^ d.leafCount > 0` for infinitely many `L`.

## Effective rewriters, uncovered shells, and build cost

### Exponentially many unmerged programs for effective equality

For a relation on pairs of closed terms, recursively enumerable means that a
partial algorithm recognizes its positive instances on the numeric encodings
of the terms. Soundness means every recognized pair has equal contextual
behavior in the calculus with combinators S (substitution), K (constant),
and J (join).

- **Hstar.EGraph.re_bottom_exponential_separation** gives a single divergent
  gate for each sound recursively enumerable relation. For every bit length
  n, it gives 2ⁿ pairwise unmerged terms of leaf count B plus n times
  **bitEncodingStride**, where B is a constant for that relation and the
  stride is the leaf count of the pairing combinator plus that of the bottom
  term. All terms have the divergent behavior bottom. When a gate converges
  it passes the bit-string payload unchanged, so a recognized collision between
  different strings of the same length certifies that the gate diverges.
  If every divergent gate incurred some collision, searching all lengths and
  all pairs of strings would recognize nonhalting. The proof uses soundness
  and recursive enumerability, with no structural restriction on the relation.
- **Hstar.EGraph.re_normalizer_bottom_exponential** gives the corresponding
  count of distinct outputs for a sound, size-nonincreasing normalizer whose
  output equality is recursively enumerable. This includes a computable
  normalizer and applies to finite rewrite or Horn systems when their effective
  equality and normalization satisfy these hypotheses.
  **Hstar.EGraph.re_kb_bottom_ball_exponential** counts irreducible bottom
  terms directly for Knuth–Bendix rewriting whenever having a common reduct
  is recursively enumerable. It also applies when normal forms are nonunique.
- **Hstar.EGraph.kbBall_semanticSchematic_card** gives the limit of the
  schematic interface by itself. It permits an oracle step between any
  contextually equal terms that decreases the simplification order. With
  those steps, every finite graph gives exactly the semantic class count at
  every horizon.

- **Hstar.EGraph.re_div_exponential_separation** strengthens the bottom
  separation to literal applications of DIV. A shared controller searches for
  an equated pair of words of the same length and returns the number for its
  first word. Each candidate converges exactly if the controller returns that
  candidate's word. The recursion theorem supplies a controller that searches
  for collisions involving itself. Any collision would force unequal
  denotations of the equated terms. The controller therefore diverges, and
  every length contributes exponentially many unmerged DIV terms at linear
  leaf count.
- **Hstar.EGraph.re_identity_delayIterates** gives one wrapper with behavior
  identity whose iterates from the identity remain pairwise unmerged. In the
  converging branch it joins a payload with the constant function returning
  that payload. Applying the resulting term to bottom repeatedly and then to
  top measures the number of iterations. Independent wrapping has an
  additional obstacle. **Hstar.EGraph.delayWrapper_absorbed_by_join** shows
  that a wrapped payload is redundant if the join already contains its
  constant-function delay, in both branches of the controller.

**Hstar.EGraph.betaCritHstar_le_eqvEntropy** gives the universal non-strict
comparison for sound equivalence relations.
**Hstar.EGraph.betaCritHstar_lt_eqvEntropy_of_leaf_wrappings** isolates a
sufficient condition for a strict whole-quotient gap. For each semantic
behavior, some minimum-size term must have distinct relation classes for
all independent choices of how many identity wrappers to attach to its
leaves. Soundness handles comparisons between different source behaviors.
Summing over the choices then boosts the partition series by a geometric
factor per leaf. The recursion-theoretic iteration theorem supplies
distinct iterations on a single input. Even a minimum-size term can have
an unobservable leaf. **Hstar.EGraph.identity_leaf_wrapping_collision**
shows that wrapping the last leaf of S K K cannot change its denotation,
regardless of the wrapper's behavior. **Hstar.EGraph.minLeafCount_identity**
checks minimality. Thus a diagonal that relies on that leaf becoming
observable in a halting branch cannot prove the required injectivity on
arbitrary minimum-size terms. A strict gap for every sound recursively
enumerable equivalence relation remains open.
[Lean proofs](../Hstar/EGraph/KBEntropyGap.lean)

### Past the covered horizon

**Hstar.EGraph.kbBall_succ_card_of_maxRuleWeight** gives the exact recurrence
for the K-only schematic rule with distilled ground rules up to leaf count d.
For each n at least d and at least one, the count at n + 1 is the count at n
plus the number of ordered pairs of irreducible children whose leaf counts sum
to n + 1 and whose left child is not a partial application of K. Distilled
rules can still act on either child. This recurrence quantifies each graph's
new work at any overshoot, including twice its covered horizon.
[Lean proof](../Hstar/EGraph/HorizonSpeedup.lean)

**Hstar.EGraph.horizon_fixed_overshoot_speedup** fixes the smaller graph and
an overshoot k. For any requested factor there are arbitrarily large search
horizons C where the smaller graph visits more than that factor times the
candidates of any larger graph that:

- covers all terms through leaf count C − k,
- has no distilled rule with a left-hand side above C − k, and
- stays within a fixed multiplicative band of the semantic class count at
  every covered size, measured by extracted representatives.

Only the established exponential *upper* bound on the semantic class count is
needed. A fixed number of added shells preserves an upper bound at any slightly
larger exponent. The smaller graph's strict base-rate gap gives the lower bound
along arbitrarily large horizons. The result covers k = 0 and all fixed positive
k. [Lean proof](../Hstar/EGraph/KBEntropyGap.lean)

**Hstar.EGraph.horizon_twice_cache_positive_saving** gives a positive
fractional saving at search leaf count twice the larger cache horizon,
along arbitrarily large horizons. The smaller graph is fixed. The larger
graph must certify all equalities in one fixed finite ball whose size
depends only on the smaller graph and its distilled-rule bound. That finite
condition absorbs the smaller graph's distilled rules and rules out one
identity prefix that the smaller graph leaves untouched. Prefixing its
earlier candidates gives a disjoint family eliminated by the larger graph.
The fraction is at least 12 raised to the negative leaf count of the prefix.
The finite merge condition is separate from a compaction band on counts.
[Lean proof](../Hstar/EGraph/KBEntropyGap.lean)

**Hstar.Diffusion.summable_quotientZetaTerm_critical** proves convergence
at the critical exponent. Let \(p\) denote the leaf count of the Church pairing
combinator. Pairing injects all ordered behavior pairs into the quotient and
adds at most \(p\) leaves. For each summable exponent \(\beta\ge0\), this gives
\(e^{-\beta p}\zeta(\beta)^2\le\zeta(\beta)\), where \(\zeta\) denotes the
quotient series. Thus \(\zeta(\beta)\le e^{\beta p}\). Continuity gives the
same bound for every finite partial sum at the critical exponent.

**Hstar.Diffusion.not_eventually_cumClassCount_exp_band** rules out the
two-sided pure exponential assumption of the original horizon theorem for
the actual quotient. The normalized count tends to zero at criticality. The
fixed-overshoot result above uses the exponential upper bound alone.
[Lean proofs](../Hstar/Diffusion/QuotientZeta.lean)

### Break-even query volume

Let B₁ and B₂ be the smaller and larger graph's build costs, S₁ and S₂ their
fixed per-query search costs, and Q the number of queries. Given S₂ < S₁,
**Hstar.EGraph.build_search_break_even_iff** gives strict dominance of the
larger investment exactly when Q > (B₂ − B₁)/(S₁ − S₂). If both the build and
per-query costs increase, **Hstar.EGraph.build_search_le_of_cost_le** rules out
a strict win at every volume.

With fallback learning, let c₁ and c₂ be the lookup charges, W the common
cost to prove an uncached class, and D the number of distinct queried classes
initially cached only by the larger graph. For nested initial caches,
**Hstar.EGraph.hybrid_upgrade_break_even_iff** gives the exact condition
(B₂ − B₁) + Q(c₂ − c₁) < DW. If the lookup charges are equal, the maximum
saving is W times the number of added classes. A build premium at least that
large never pays off. [Lean proofs](../Hstar/EGraph/Atlas.lean)

For independent queries with the same distribution, each added class a is
encountered with probability 1 − pₐ^Q, where pₐ is its probability of being
missed in one query. **Hstar.EGraph.Occupancy.expected_hybrid_upgrade_cost_sub**
replaces D by the sum of these probabilities and computes the exact expected
difference in total cost. [Lean proof](../Hstar/EGraph/Occupancy.lean)

## Reproduce the checks

All headline theorems and their axiom reports are pinned in
[Test/Headlines](../Test/Headlines).

```sh
lake build Hstar.EGraph.KnuthBendix Hstar.EGraph.HarmonicCeiling \
  Hstar.EGraph.HorizonSpeedup Hstar.EGraph.DivObstruction Hstar.EGraph.KBEntropyGap \
  Hstar.EGraph.Atlas Hstar.EGraph.Occupancy
lake env leanchecker Hstar.EGraph.DivObstruction
lake env leanchecker Hstar.EGraph.KBEntropyGap
lake test
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.HarmonicCeiling
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.HorizonSpeedup
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.DivObstruction
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.KBEntropyGap
lake test
```
