# Enumerative Program Synthesis Speedup from Larger E-Graphs

[How much theory buys a compact program repository?](axiom-compression.md) asks
how much theory is needed to keep an E-graph within 10% of optimal compaction.
This note frames the **converse**: why investing in ever-larger, near-optimal
E-graphs pays off dramatically in a concrete downstream task—**enumerative
program synthesis**.

The pitch is simple. When searching for a program meeting a specification by
enumerating closed SKJ terms up to complexity $C$, an E-graph (paired with a
Knuth–Bendix rewrite system distilled from it) deduplicates semantically
equivalent candidates before they are evaluated. A larger E-graph does not
merely shave off a constant overhead:

1. **Exponential speedup over naive enumeration** via schematic + distilled
   Knuth–Bendix rewriting, and **sustained $\ge 2\times$ marginal speedup**
   from $G_{N-1}$ to $G_N$ at **linear** target complexity $C = \Theta(N)$ as
   the E-graph doubles in size ($2^{N-1} \to 2^N$ E-classes).
2. **A halting-memorization lever via `DIV`:** semantically, `DIV x` collapses
   every closed program `x` to just two equivalence classes (`BOT` or `TOP`).
   Any fixed finite Knuth–Bendix system must leave undecided `DIV x` terms as
   distinct irreducible normal forms—it can only collapse what it has
   explicitly proved or memorized. Lower-bounding the density of undecided
   `DIV x` terms pushes down the deduplication factor of any fixed finite
   rewriter and forces a strict gap above the true semantic quotient.

## Starting points already in the repository

The formal machinery is largely in place:

- **[Hstar/EGraph/KnuthBendix.lean](../Hstar/EGraph/KnuthBendix.lean):**
  Defines `SchematicSystem` (instantiated by `kSchematic` for `K x y -> x`),
  `EGraphSaturated G R`, and the combined rewrite relation `KBStep R G`
  (`R` union `distillLookup G`). Already proves soundness, strict
  `termLt`-decrease, strong normalization (`kb_terminates`), zero
  proper-subterm overlaps (`extractMin_R_irreducible`,
  `distillRules_R_irreducible`), and joinable root overlaps
  (`kb_root_overlap_joinable`).
- **[Hstar/EGraph/Distill.lean](../Hstar/EGraph/Distill.lean):**
  Executable minimum representative extraction (`extractMin`), interreduced
  ground rules (`distillRules`), and full termination + confluence of ground
  distillation (`distill_terminates`, `distill_confluent`, `distill_unique_nf`).
- **[Hstar/EGraph/BottomUp.lean](../Hstar/EGraph/BottomUp.lean):**
  Raw shell counts (`rawShell_card_lower`, $12^L$), `K`-free shell bounds
  (`kFreeShell_card_le`, $11^L$), and single-build speedup
  (`bottomUp_kFree_single_build_speedup`).
- **[Hstar/EGraph/Compression.lean](../Hstar/EGraph/Compression.lean):**
  Exact node/class compaction definitions and the 10% gap certificate
  (`sandwich`, `ten_percent`).
- **[Hstar/Div.lean](../Hstar/Div.lean):**
  SKJ-definable `Term.div` with its two-value collapse `Behavior.div_range`
  (`app div x = BOT ∨ app div x = TOP`), `div_equiv_top`, and `div_equiv_bot`.
- **[Hstar/EGraph/Grid.lean](../Hstar/EGraph/Grid.lean)** &
  **[Hstar/EGraph/Advantage.lean](../Hstar/EGraph/Advantage.lean):**
  Computable-estimator undecidability via `PartrecCompiler` and
  `halting_problem_not_re`, plus quotient Levin-search speedups.

## Target 1: Horizon deduplication at linear $C = \Theta(N)$ (and the harmonic ceiling)

### Warm-up: canonical `KB`-normal forms

`KnuthBendix.lean` is one step from full confluence of `KBStep R G` whenever
`R` is locally confluent (in particular for `kSchematic`): we already have
`kb_terminates`, `kb_root_overlap_joinable`, and no proper-subterm overlaps
with distilled rules. Finishing local confluence and applying Newman's lemma
gives a canonical normal form `kbNF R G t` for every term `t`, so the
deduplicated search space at complexity $C$ is simply the finset of
`KBStep R G`-normal forms of size $\le C$.

### The $G_N$ vs. $G_{N-1}$ linear-$C$ theorem

Consider a family of sound E-graphs $G_N$ with $\approx 2^N$ E-classes, each
compacted within a realistic **5%–10% band** of the semantic optimum on its
covered shells (staying strictly away from 0% slack avoids the exact-compaction
undecidability wall in `Grid.lean`).

**Goal:** Show that for every $N$, there is a complexity horizon
$C = d_N = \Theta(N)$ such that enumerating closed terms up to complexity $C$
deduplicated by $G_N$ (or `KBStep R G_N`) visits at least $2\times$ fewer
candidates than deduplicating by $G_{N-1}$.

**Proof tactic:**
- Let $d_N$ be the shell depth covered by $G_N$'s $\approx 2^N$ E-classes
  (for exponential shell growth $b_*^d \approx 2^N$, we get $d_N = \Theta(N)$
  automatically).
- At $C = d_N$, $G_N$ covers the shell directly—paying roughly one E-class per
  semantic equivalence class (perturbed by at most $1.10 / 1.05 \approx 1.05$
  from the 5%–10% band).
- By contrast, $G_{N-1}$ only covers up to $d_{N-1} < d_N$, so at depth $d_N$
  it must enumerate unmerged top-level pairs `(c_1, c_2)` drawn from its
  covered classes. Even a single missing shell introduces a Catalan-style
  convolution blowup of order $\Omega(d_N)$ (easily $\ge 2\times$, and in fact
  growing with $N$).

### Why we also want the harmonic-series ceiling

A subtle trap is trying to get a $2\times$ drop at linear $C = cN$ for *every*
$N$ purely from improving the asymptotic Knuth–Bendix growth base $b_N$ (where
normal forms of size $C$ scale like $b_N^C$). That is mathematically
impossible: for any monotone sequence $1 < b_* \le b_N \le b_{N-1} \le b_0$,
the telescoping sum $\sum_{N=1}^\infty \ln(b_{N-1} / b_N) \le \ln(b_0 / b_*) < \infty$
converges, so $\ln(b_{N-1}/b_N) \ge (\ln 2)/(cN)$ cannot hold for all $N$ (the
harmonic series diverges).

Formalizing this short 10-line ceiling lemma alongside the positive theorem
clarifies the division of labor:
- **Knuth–Bendix rewriting** supplies the exponential $(b_0 / b_N)^C$ speedup
  over naive enumeration.
- **Growing the E-graph horizon $d_N$** supplies the sustained $\ge 2\times$
  marginal speedup at linear $C = \Theta(N)$ for every $N$.

## Target 2: The `DIV(x)` halting-memorization lever

A sharp, clean bridge between Knuth–Bendix rewriting and undecidability is
`Term.div` (`Hstar/Div.lean`). Semantically, `DIV` is a two-valued oracle for
convergence:

- `Behavior.div_range`: for every closed term `x`, `DIV x` denotes either
  `BOT` or `TOP`. Thus the entire shell $\{ \mathtt{DIV}\, x : |x| \le C \}$
  has **at most 2** semantic equivalence classes.

Now fix any finite Knuth–Bendix system `KBStep R G_{N-1}` (with a finite
ground table `G_{N-1}` and a sound schematic system `R`, such as `kSchematic`
or any bounded finite Horn/rewrite theory).

**Goal A (exponential separation on `DIV`-wrapped shells):**
Show that on the shell of `DIV x` terms at linear complexity $C = d_N + O(1)$,
if $G_{N-1}$ does not represent `DIV x` for terms `x` in the newly covered
shell of $G_N$, then `KBStep R G_{N-1}` leaves those `DIV x` terms as
pairwise-distinct irreducible normal forms—while $G_N$ collapses all of them
to at most 2 classes (`BOT` and `TOP`). This gives an $\Omega(2^N)$
deduplication factor at linear $C = \Theta(N)$, not just $2\times$.

**Goal B (halting-memorization obstruction):**
Using `PartrecCompiler` and `halting_problem_not_re` (as in `Grid.lean`),
prove that no fixed computable sound rewrite/Horn system can decide `DIV x`
on all closed terms: any such system leaves infinitely many genuinely
divergent (or convergent) `DIV x` terms unmerged with `BOT`/`TOP`. In short,
Knuth–Bendix cannot algebraically solve halting; to deduplicate `DIV`-shells
it must memorize halting instances in the E-graph.

## Target 3: Positive density of undecided `DIV(x)` terms ($b_{N-1} > b_*$)

Target 2 acts on a structured `DIV`-wrapped slice. The deeper question—and the
strongest lever against any fixed finite Knuth–Bendix table—is what happens on
**full** size shells (or grammar-weighted shells):

> Does every fixed finite `KBStep R G_{N-1}` leave a **positive density** (or
> exponentially growing family with base $> b_*$, or at least a nontrivial
> exponential subfamily) of undecided `DIV x` terms, strictly pushing down the
> fixed-KB deduplication factor?

**Suggested proof tactics:**
1. **Combinatorial irreducibility family (easiest clean win):**
   Follow the `kFreeShell` template from `BottomUp.lean`. Construct a family
   $\mathcal{F}_L$ of closed terms `x` of size $L$ (for example, `K`-free and
   `TOP`-free terms built from a safe sub-alphabet of combinators) such that:
   - $|\mathcal{F}_L| \ge \alpha^L$ for an explicit base $\alpha > 1$,
   - every `x ∈ F_L` is `R`-irreducible and not represented in the finite
     ground E-graph $G_{N-1}$ once $L$ exceeds the maximum LHS size of
     `distillRules G_{N-1}` (so `DIV x` is `KBStep R G_{N-1}`-irreducible).
   Then `DIV` collapses all $\ge \alpha^L$ terms of $\{ \mathtt{DIV}\, x : x \in \mathcal{F}_L \}$
   to 2 semantic classes, while `KBStep R G_{N-1}` keeps all $\ge \alpha^L$ of
   them as distinct normal forms!
2. **Avoiding trivial collapse:**
   Be careful with `K`-erasure (`K a b = a`) and `TOP`-absorption (`J TOP x = TOP`),
   which collapse large subtrees unconditionally. Working over a `K`-free,
   `TOP`-free fragment (or counting normal forms after `kSchematic` reduction)
   keeps the argument clean and prevents trivial shortcuts.
3. **Connecting to semantic base rate ($b_{N-1} > b_*$):**
   Even better: if `x` is drawn from a family whose `KBStep R G_{N-1}`-normal
   forms already grow at rate $b_{N-1}^L$, wrapping in `DIV` or inserting
   `DIV`-gadgets as subterms (`Hstar/Diffusion/FiberEntropy.lean` style)
   quantifies the exact entropy/branching-rate penalty paid by any fixed finite
   rewrite system that fails to decide `DIV`.

## Advice & pitfalls to keep in mind

- **Keep raw syntax, KB-normal forms, and semantic classes strictly separate.**
  A constant fraction of raw syntax is trivial (`K`-redexes or `TOP`), so
  always state deduplication ratios relative to a well-defined baseline (raw
  shells, `kSchematic`-normal forms, or `KBStep R G_{N-1}`-normal forms).
- **Stay in the 5%–10% compaction band for horizon theorems.** Requiring 0%
  compaction slack invites undecidability (`Grid.lean`); the 5%–10% band is
  both practically realistic and robust to small perturbations.
- **Start small and concrete.** Proving confluence of `KBStep kSchematic G`,
  the harmonic ceiling, and the explicit `DIV`-wrapped `kFreeShell` lower
  bound are each self-contained, high-impact milestones that immediately
  validate the full picture before tackling tighter asymptotic base bounds.
