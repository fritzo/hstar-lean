# Enumerative Program Synthesis Speedup from Larger E-Graphs

[How much theory buys a compact program repository?](axiom-compression.md) asks
how much theory is needed to keep an E-graph within 10% of optimal compaction.
This note records the **converse**: why investing in ever-larger, near-optimal
E-graphs pays off dramatically in **enumerative program synthesis**, together
with the exact Lean formalizations resolving each target.

When searching for a program meeting a specification by enumerating closed SKJ
terms up to complexity $C$, an E-graph (paired with a Knuth–Bendix rewrite
system distilled from it) deduplicates semantically equivalent candidates
before evaluation. All four milestones below are formalized with zero `sorry`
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
   compaction, alongside the Catalan single-shell caveat linking the $\Omega(d)$
   blowup to boundary divergence of `quotientZeta betaCritHstar`.
3. **`DIV(x)` exponential separation & halting-memorization obstruction**
   ([DivObstruction.lean](../Hstar/EGraph/DivObstruction.lean)):
   Proves an **unconditional** $\Omega(2^N)$ separation at linear complexity
   $C = A N + B + L_{\mathrm{div}} = \Theta(N)$ on `DIV`-wrapped shells
   (requiring neither saturation nor smoothness), and proves that every sound
   RE rewrite/Horn system splits divergent `DIV x` terms into infinitely many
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
  blowup on full shells is tied to boundary divergence of
  `quotientZeta betaCritHstar` (Conjecture C3 in [todo.md](todo.md)).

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

## Reproduce the checks

All headline theorems and their axiom reports are pinned in
[Test/Headlines.lean](../Test/Headlines.lean).

```sh
lake build Hstar.EGraph.KnuthBendix Hstar.EGraph.HarmonicCeiling \
  Hstar.EGraph.HorizonSpeedup Hstar.EGraph.DivObstruction Hstar.EGraph.KBEntropyGap
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.KnuthBendix
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.HarmonicCeiling
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.HorizonSpeedup
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.DivObstruction
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Hstar.EGraph.KBEntropyGap
lake test
```
