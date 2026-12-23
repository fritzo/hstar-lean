# Enumerative program synthesis with larger E-graphs

An E-graph stores equivalence classes of expressions and their application
nodes. Here expressions are closed terms in the untyped combinatory calculus
with \(S\) (application distribution), \(K\) (the constant combinator), and
\(J\) (join). Size is the number of primitive combinator leaves. The
contextual observation quotient \(H^*\) identifies terms with the same
observable behavior in every context. A sound rewrite or merge identifies
only terms equal in that quotient.

Candidate counts measure irreducible terms visited at a size cutoff.
Exponential separation measures how many terms an effective equality relation
can leave unmerged inside a single semantic class. Cost comparisons charge
initial construction, lookups, and online proving under explicit workload
models.

## Horizon savings

Let \(G_1\) be a fixed smaller finite sound congruence-closed E-graph and
\(G_2\) a larger cache. Coverage through size \(d\) means every term of size
at most \(d\) is represented. These candidate bounds use contextual
\(K x y \to x\) reduction together with the ground rules distilled from each
graph. Their conclusions hold at arbitrarily large cutoffs with the stated
hypotheses.

| Checked theorem | Guarantee and conditions |
| --- | --- |
| [horizon_fixed_overshoot_speedup](../Hstar/EGraph/KBEntropyGap.lean) | Fix an overshoot \(k\). For any requested factor, there are arbitrarily large search cutoffs \(C\) where \(G_1\) visits more than that factor times the candidates of every \(G_2\) covering through \(C-k\), with distilled left-hand sides of size at most \(C-k\) and a fixed compaction band at every covered size. The band bounds the number of extracted representatives by a fixed multiple of the semantic class count. |
| [horizon_twice_cache_positive_saving](../Hstar/EGraph/KBEntropyGap.lean) | Fix \(G_1\) and its distilled-rule size bound. There is a positive savings fraction at search cutoffs \(C=2d_2\) for arbitrarily large \(d_2\), provided \(G_2\) merges every contextually equal pair in one fixed finite ball determined by \(G_1\) and its rule bound. For a graph covering through \(d_2\), this compares the graphs beyond that coverage. |

The fixed-overshoot proof uses an exponential upper bound on semantic
class counts. The twice-coverage proof uses specific finite merges, which
must be established separately from a compaction band on counts. The
theorems fix the smaller graph. A factor at a particular cutoff or for two
jointly growing caches remains a separate question. The exact next-shell
recurrence `kbBall_succ_card_of_maxRuleWeight` counts the uncovered work
above the distilled-rule limit from pairs of irreducible children.
[HorizonSpeedup.lean](../Hstar/EGraph/HorizonSpeedup.lean)

### Retired pure-exponential toy-model bound

The legacy `horizon_convolution_speedup` and `horizon_two_x_speedup` give
conditional toy-model bounds under
\(c_1b^n \le Q(n) \le c_2b^n\), where \(Q(n)\) is the cumulative semantic
class count through leaf count \(n\), \(c_1,c_2>0\), and \(b>1\).
`not_eventually_cumClassCount_exp_band` proves this hypothesis impossible
for \(H^*\), even eventually. The factor-of-two corollary is vacuous for
the actual quotient. [Conditional theorems](../Hstar/EGraph/HorizonSpeedup.lean) · [Refutation](../Hstar/Diffusion/QuotientZeta.lean)

The quotient series `quotientZeta` sums \(e^{-\beta L(c)}\) over semantic
classes \(c\), with \(L(c)\) the minimum representative leaf count and
\(\beta\) the exponent. `summable_quotientZetaTerm_critical` proves
convergence at the threshold \(\beta_*=\texttt{betaCritHstar}\). Church
pairing injects ordered pairs of classes at fixed overhead \(p\) leaves,
giving \(e^{-\beta p}\zeta(\beta)^2\le\zeta(\beta)\) for the quotient
series \(\zeta(\beta)=\texttt{quotientZeta}(\beta)\) at summable exponents
\(\beta\ge 0\). The resulting bound passes to every finite partial sum at
the threshold by continuity. The normalized count \(Q(n)e^{-\beta_*n}\)
tends to zero. [QuotientZeta.lean](../Hstar/Diffusion/QuotientZeta.lean)

### Rewrite and growth scope

Full Knuth–Bendix distillation with contextual \(K\) reduction can be
nonconfluent, even with saturation. `kb_kSchematic_not_confluent` gives a
five-class counterexample. Filtering partially applied \(K\) heads from
the ground rules gives confluence for a \(K\)-saturated graph
(`kbNoK_confluent`). The covered-candidate bound
`kbIrreducible_represented_card_le` uses canonical extraction and holds
without confluence. `harmonic_ceiling_not_eventually` rules out sustained
constant-factor savings at search horizons linear in graph size from
successive drops in the exponential base alone.
[KnuthBendix.lean](../Hstar/EGraph/KnuthBendix.lean) · [HarmonicCeiling.lean](../Hstar/EGraph/HarmonicCeiling.lean)

## Exponential separation for effective rewriting

A recursively enumerable equivalence relation has a partial recognizer for
related pairs on numeric encodings of closed terms.
`re_div_exponential_separation` proves that for **every sound recursively
enumerable relation**, there are constants \(A>0\) and \(B\) such that for
each bit length \(n\), \(2^n\) terms of size at most \(B+An\) remain
pairwise unmerged. Every term is a literal application of `DIV`, the
convergence tester, and denotes bottom, the divergent behavior. A shared
controller searches for a collision and, if it finds one, makes exactly
one of the equated arguments converge. Soundness forces that controller
to diverge. The theorem applies to effective rewrite or Horn equivalence
relations with the stated soundness. `kbBall_semanticSchematic_card`
gives perfect deduplication for a schematic relation that uses semantic
equality as an oracle. [DivObstruction.lean](../Hstar/EGraph/DivObstruction.lean)

The separation is inside one semantic class. The whole-quotient theorem
`bstar_lt_bJoinExtremeKB` proves a strict base-rate gap for every finite
sound congruence-closed graph using its distilled rules and the contextual
rules \(Kxy\to x\), \(J\,\mathrm{BOT}\,x\to x\), and
\(J\,\mathrm{TOP}\,x\to\mathrm{TOP}\). Here \(\mathrm{BOT}\) denotes the
literal bottom term and \(\mathrm{TOP}\) the literal top term. The proof
chooses an unrepresented identity wrapper larger than either literal
join head. Inserting it preserves irreducibility and independently
increases the available leaf choices. The baseline's candidate base is
\(e^{\texttt{betaJoinExtremeKB}(G)}\) and the semantic base is
\(e^{\beta_*}\). The original `bstar_lt_bKB` treats the contextual constant
rule alone alongside the distilled rules. Both count irreducible
candidates.
Schematic \(SKx\to I\), join idempotence, and arbitrary effective
simplifiers are outside this strict base-rate theorem.

`betaCritHstar_lt_eqvEntropy_of_leaf_wrappings` gives a separate strict
gap when each behavior has a minimum-size representative that retains
distinct relation classes for all independent identity-wrapper choices.
Single-input iteration only tests one input. For example, the final leaf
of the minimum-size identity \(S K K\) is unobservable under every
wrapper (`identity_leaf_wrapping_collision`). The strict whole-quotient
gap under soundness and recursive enumerability alone remains open.
[KBEntropyGap.lean](../Hstar/EGraph/KBEntropyGap.lean)

## Break-even query volume

Let \(B_1,B_2\) be the build costs of the smaller and larger caches,
\(\Delta B=B_2-B_1\), and \(Q\) the number of queries. All costs use the
same unit. The models give the following winning regimes.

1. **Bulk construction versus fallback learning.** For nested initial
   caches with a common class key, let \(W\) be the cost of proving one
   uncached class, \(c_1,c_2\) the lookup charges, \(M\) the number of added
   classes, and \(D\) the number of those classes queried at least once.
   Each stream learns a class on its first miss and reuses it thereafter.
   The upgrade wins exactly when
   \[
     \Delta B + Q(c_2-c_1) < WD.
   \]
   With equal lookup charges and \(M>0\), a build cost per added class
   \(\Delta B/M\) at least \(W\) rules out a strict win at every query
   volume. A lower cost per class pays off only if the workload visits
   enough added classes to recover the premium. For independent queries
   with the same distribution, \(D\) has expectation
   \(\sum_a (1-p_a^Q)\) over added classes \(a\), where \(p_a\) is the
   probability that a single query does not request class \(a\). This
   gives the exact expected comparison.
   [hybrid_upgrade_break_even_iff and hybrid_upgrade_never_wins](../Hstar/EGraph/Atlas.lean) · [expected_hybrid_upgrade_cost_sub](../Hstar/EGraph/Occupancy.lean)
2. **Shared initial atlas with private fallback caches.** When the build
   premium is paid once and workers keep their fallback discoveries
   private, apply the same accounting to each worker. For worker \(j\)
   with \(Q_j\) queries touching \(D_j\) distinct added classes, the
   combined condition is
   \[
     \Delta B + \sum_j Q_j(c_2-c_1) < W\sum_j D_j .
   \]
   A class can save a fallback for each worker that encounters it.
   For one shared fallback cache use the size of the union of the
   workers' encountered added classes. The private-cache formula follows
   by summing the single-stream identity and holds for arbitrary worker
   traces. [hybrid_upgrade_cost_sub](../Hstar/EGraph/Atlas.lean)
3. **Repeated enumeration with recurring savings.** If each query on the
   covered horizon incurs a fixed search cost \(S_1\) with the smaller
   graph and \(S_2<S_1\) with the larger graph, the larger build strictly
   wins when \(Q>\Delta B/(S_1-S_2)\). Those savings must recur after
   accounting for any learning the system shares. Candidate counts can
   establish deduplication potential, while the cost per visit, lookup,
   and fallback determine actual search cost.
   [build_search_break_even_iff](../Hstar/EGraph/Atlas.lean)

## Measurements at practical atlas sizes

At \(10^5\)–\(10^8\) stored classes, the break-even inputs and candidate
ratios still need measurement on the workload and architecture under study.

- New classes and cumulative classes by leaf count, together with covered
  and uncovered candidate counts under the actual simplifier. Compare both
  graphs at the same search cutoffs, including cutoffs beyond coverage.
- Query hit rates, the number of distinct added classes touched, and how
  quickly each workload learns its misses. Measure both shared and private
  fallback caches when comparing workers.
- Incremental saturation cost per added class, lookup and maintenance cost,
  and fallback proving cost on the same workload. Record how costs vary
  across classes and how much per-query deduplication saving persists after
  learning.

The [extensional atlas note](extensional-atlas.md) gives the surrounding
architecture and the [axiom compression note](axiom-compression.md) gives
the compaction model.

## Reproduce the checks

Headline statements and axiom reports are pinned in
[Test/Headlines](../Test/Headlines).

```sh
lake build Hstar.EGraph.HorizonSpeedup Hstar.EGraph.KBEntropyGap \
  Hstar.EGraph.DivObstruction Hstar.Diffusion.QuotientZeta \
  Hstar.EGraph.Atlas Hstar.EGraph.Occupancy
lake env leanchecker Hstar.EGraph.KBEntropyGap
lake env leanchecker Hstar.EGraph.DivObstruction
lake env leanchecker Hstar.Diffusion.QuotientZeta
lake test
```
