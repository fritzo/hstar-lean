# Proof Complexity and Non-Uniform Advice in an Extensional Truth Store

[The Extensional Atlas](extensional-atlas.md) frames a persistent E-graph as
amortized advice shared across provers and queries, and
[enumeration-speedup.md](enumeration-speedup.md) analyzes deduplication for
bottom-up program search. This note isolates a complementary question from
**proof complexity**:

> Why store *extensional truths* (an $H^*$ E-graph quotient) rather than
> *proofs* (a nominal theorem/proof repository) or *flat statement indexes*
> (an exact-match or vector store)?

The answer turns on three properties specific to $H^*$ and `SKJ`:

1. **Zero semantic merge conflicts across heterogeneous provers** (via
   maximality / Hilbert–Post completeness of $H^*$): unlike arbitrary
   non-maximal theories where two consistent extensions can collide on merge,
   any two sound workers exploring $H^*$—even with different axioms, proof
   tactics, or heuristics—are guaranteed to fuse without inconsistency.
2. **A heavy, low-rank proof-size tail for every computable proof checker**
   (Cook–Reckhow in `SKJ`): for *every* sound computable proof checker $V$ for
   $H^*$, the distribution of shortest proof length $p_V$ at theorem size $n$
   has both a **constant-density unprovable cliff** ($p_V = \infty$) and an
   **inverse-polynomial super-computable provable tail**
   ($F(n) < p_V < \infty$ for any computable $F$, infinitely often).
3. **Multiplicative advice reuse via congruence closure**: both heavy tails are
   driven by tiny, reusable cores (`DIV u` of size $O(1)$ or $O(\log n)$) that
   propagate into huge contextual slices. Storing the *truth* of one such core
   as an $O(1)$ E-graph edge—discarding its $> F(n)$ proof—simultaneously
   collapses the entire downstream slice in $O(1)$ lookup time, something
   neither a nominal proof store nor a flat statement cache can do.

## Starting points already in the repository

- **[Hstar/Div.lean](../Hstar/Div.lean):**
  SKJ-definable `Term.div`, its two-value collapse `Behavior.div_range`
  (`app div x = BOT ∨ app div x = TOP`), `div_equiv_top`, and `div_equiv_bot`.
- **[Hstar/EGraph/DivObstruction.lean](../Hstar/EGraph/DivObstruction.lean):**
  `re_bottom_exponential_separation`, literal `DIV` exponential separation for
  arbitrary sound RE equivalence relations, and `no_computable_div_decider` via
  `PartrecCompiler` and `halting_problem_not_re`.
- **[Hstar/EGraph/Advantage.lean](../Hstar/EGraph/Advantage.lean):**
  Exponential congruence amplification (`congruence_amplification_exp`) from
  importing a single external equality.
- **[Hstar/EGraph/Atlas.lean](../Hstar/EGraph/Atlas.lean):**
  Conflict-free atlas fusion (`Atlas.consistent`, `merge_synergy`) and
  trivialization of false orderings (`Derives.false_j_le_k_trivializes`).
- **[Hstar/EGraph/Grid.lean](../Hstar/EGraph/Grid.lean):**
  Undecidability of uniform constant-factor compaction for computable sound
  estimators.

## Target 1: Theorem-size vs. proof-size density (Cook–Reckhow in `SKJ`)

Formalize a sound computable proof checker for $H^*$ equations as a decidable
(or computable) relation `V : Term → Term → ℕ → Bool` (encoding a proof $\pi$
as a natural number of bit-length or code size $|\pi|$) satisfying soundness:
`V u v π = true → denoteTerm u = denoteTerm v`. Define the shortest proof size
$p_V(u, v) \in \mathbb{N} \cup \{\infty\}$.

To guard arbitrary closed terms `y` cleanly against `TOP`-absorption, use a
simple non-`TOP` wrapper such as `guard y := pair K y` (for standard Scott/Church
pairing `pair a b = λ f. f a b`): for **every** closed SKJ term `y`,
`(pair K y) K BOT BOT = K BOT BOT = BOT ≠ TOP`, so `denoteTerm (guard y) ≠ TOP`
unconditionally.

### Theorem A: Constant-density unprovable cliff ($p_V = \infty$)

**Goal:** Prove that for every sound computable proof checker $V$ for $H^*$,
there exists a single divergent closed term `u*` (of constant size
$c = |u^*|$) such that for **every** closed SKJ term `y`, the true $H^*$
equation

$$J\, (\mathrm{DIV}\, u^*)\, (\mathrm{guard}\, y) \;=\; \mathrm{guard}\, y$$

has $p_V = \infty$ (no $V$-proof of any length).

**Proof tactic:**
- If `V` proves `J (DIV u) (guard y) = guard y` for *any* `y`, soundness forces
  `denoteTerm (J (DIV u) (guard y)) = denoteTerm (guard y) ≠ TOP`, so
  `DIV u ≠ TOP`, hence `u` must diverge (`Behavior.div_range`).
- Because `V` is computable, `∃ y π, V (J (DIV u) (guard y)) (guard y) π = true`
  is recursively enumerable in `u`. By `halting_problem_not_re` (via
  `PartrecCompiler`), some divergent `u*` is missed by this RE predicate.
- As `y` ranges over all closed terms of size $n - O(c)$ (or over minimal
  representatives of all `cumClassCount` semantic classes), this yields a
  **strictly positive constant density** $\ge 12^{-O(c)} > 0$ of true size-$n$
  equations with $p_V = \infty$.

### Theorem B: Inverse-polynomial super-computable provable tail ($F(n) < p_V < \infty$)

**Goal:** Prove that for every sound computable proof checker $V$ and **every**
computable proof-length bound $F : \mathbb{N} \to \mathbb{N}$ (polynomial,
exponential, tower, etc.), there exist infinitely many $n$ for which at least
an **inverse-polynomial fraction** $n^{-O(1)}$ of size-$n$ terms `t` satisfy
the true (and $\Sigma^0_1$-provable, when $V$ is $\Sigma^0_1$-complete) $H^*$
equation `t = TOP`, yet every $V$-proof of `t = TOP` has length $> F(n)$.

**Proof tactic:**
- For any closed term `u` of size $k = |u|$, consider the **decidable**
  bounded-search predicate
  $$D_F(u) \;\iff\; \exists y,\; |y| \le 2^k \;\land\; \exists \pi,\; |\pi| \le F(2^k + k + C) \;\land\; V\bigl(J\,(\mathrm{DIV}\,u)\,(\mathrm{guard}\,y),\;\mathrm{TOP},\;\pi\bigr) = \mathrm{true}.$$
- By soundness of $V$, if $D_F(u)$ holds then `u` **must halt** (if `u`
  diverged, `J (DIV u) (guard y) = guard y ≠ TOP`).
- Since $D_F$ is decidable and halting is undecidable, there are infinitely
  many halting programs `u` (of size $k = |u|$) with `¬ D_F u`.
- Setting $n = 2^k + k + C$, for **every** closed term `y` of size
  $n - k - C$, `J (DIV u) (guard y) = TOP` is true in $H^*$ (and provable in
  any $\Sigma^0_1$-complete checker $V$), yet has shortest $V$-proof length
  $> F(n)$.
- Since `y` ranges over all raw terms of size $n - k - C$, the density among
  size-$n$ terms is $\approx 12^{-k} = n^{-\log_2 12} = n^{-O(1)}$.

## Target 2: Proof-oblivious E-graph advice vs. proof stores and flat caches

Both heavy tails in Target 1 are **low-rank**: a single hard core `DIV u = TOP`
of size $k = O(\log n)$ (or `DIV u* = BOT` of size $O(1)$) induces an
$n^{-O(1)}$ (or $\Omega(1)$) slice of size-$n$ equations whose individual
$V$-proofs all exceed $F(n)$ (or $\infty$).

**Goal A (Proof-oblivious compression + congruence collapse):**
Formulate and prove the contrast between:
- **A flat theorem cache / exact-match store:** caching the single proved
  equation `DIV u = TOP` removes only $1$ equation from the $> F(n)$ tail; all
  $n^{-O(1)} \cdot 12^n$ contextual instances `J (DIV u) (guard y) = TOP`
  remain misses until individually re-proved.
- **An extensional E-graph advice store:** discarding the $> F(n)$ proof and
  importing the single $O(1)$ merge `DIV u = TOP` (plus the base `J TOP x = TOP`
  law) collapses the entire contextual slice via congruence closure in $O(1)$
  lookup time per query—combining unbounded proof compression with
  multiplicative congruence reuse (`congruence_amplification_exp`).

**Goal B (Nominal duplication vs. extensional collapse):**
Consider $k$ independent libraries or workers that each define a syntactically
distinct implementation $f_1, \dots, f_k$ of the same $H^*$ behavior (which
by `DivObstruction.lean` no fixed RE normalizer can collapse automatically),
and each proves $m$ contextual properties over its own $f_i$.
- Show that $k - 1$ extensional bridge merges $f_1 = f_2 = \dots = f_k$ in an
  E-graph collapse all $k \cdot m$ duplicated entries to $m$ classes and
  simultaneously resolve all $k^2 m$ cross-library queries—whereas a nominal
  store duplicates $k \cdot m$ entries and requires $\binom{k}{2}$ pairwise
  bridge lemmas to transfer results across all pairs of libraries.
- Record cleanly why Hilbert–Post maximality of $H^*$ (soundness with respect
  to the unique maximal consistent sensible theory, `Atlas.consistent`)
  guarantees that fusing sound deltas from arbitrary heterogeneous provers
  cannot introduce a semantic merge conflict.

## Honest scope and advice

- **Asymptotic vs. numerical constants:** The proven density constants
  $12^{-O(|u^*|)}$ and $n^{-\log_2 12}$ are mathematically clean and
  unconditional over all sound computable checkers $V$, but numerically tiny
  because `Term.div` and `u*` are large SKJ terms. State the theorems cleanly
  without overselling the numerical constants.
- **Infinitely often:** Theorem B holds for *infinitely many* $n$ (matching the
  sparse jumps of Busy-Beaver halting times), not every $n$.
- **Keep everything concrete to `Hstar.Term` and `denoteTerm`:** Avoid abstract
  boilerplate that doesn't depend on `SKJ` / `H*`; lean directly on
  `PartrecCompiler`, `Div.lean`, `DivObstruction.lean`, and `Advantage.lean`.
