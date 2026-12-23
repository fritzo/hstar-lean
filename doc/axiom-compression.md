# Axiom Compression in Extensional E-Graphs

*A high-level research and formalization note for `hstar-lean`.*

---

## 1. Motivation

In the lattice of sensible $\lambda$-theories for `SKJ / SKJA`, the contextual
observation quotient $H^*$ is the unique maximal consistent theory—and therefore
achieves the **maximum possible compression** of closed terms into E-classes.
Because $H^*$ is $\Pi^0_2$-complete (and $\Pi^1_1$ under full oracle closure),
no fixed recursive axiom system can enumerate it completely.

This reframes the drive to discover new mathematical axioms as a **compression
problem**: given a finite E-graph covering the simplest $N$ behaviors of $H^*$,
how many bits of additional axioms are required to compress that E-graph to
within a factor of $1 + \varepsilon$ (say $\varepsilon = 0.10$) of optimal
storage?

In algorithmic information theory, this is the **resource-bounded Kolmogorov
structure function** of the finite equivalence relation $H^* \!\upharpoonright
U_L$, paired with a two-part Minimum Description Length (MDL) tradeoff: an axiom
is compression-justified at scale $N$ when its congruence-amplified E-class
reduction exceeds its own description length.

---

## 2. Target Formalization

Build on `Hstar.EGraph.Atlas` (`Derives`, `DerivesEq`, `Atlas`),
`Hstar.EGraph.BottomUp` (`rawShell`), and `Hstar.EGraph.Advantage`
(`congruence_amplification_exp`).

### Core Definitions

Fix a finite shell $U_L \subseteq \mathrm{Term}$ (e.g., terms of leaf count
$\le L$, or the smallest $N$ represented $H^*$ classes, where $L = \Theta(\log
N)$).

- **Optimal quotient size:**
  $$N(L) \;=\; |U_L / {\equiv_{H^*}}|.$$
- **Axiom-compressed quotient size:** For a sound finite axiom set $A$ of bit
  length $|A|$ (either ground facts in `Atlas.pos` or finite schematic rules)
  and an optional derivation/saturation budget $t$:
  $$N_{A,t}(L) \;=\; |U_L / {\equiv_{A,t}}| \;\ge\; N(L).$$
- **$\varepsilon$-optimal axiom complexity:**
  $$A_\varepsilon^t(N) \;=\; \min\Bigl\{\,|A| \;\Big|\; A \text{ sound for } H^*
  \text{ and } N_{A,t}(L) \le (1 + \varepsilon)\,N(L)\,\Bigr\},$$
  with $A_\varepsilon(N)$ denoting the unbounded-budget ($t = \infty$) limit.

### The Three Asymptotic Regimes

As $N \to \infty$ (with realistic saturation budget $t = \mathrm{poly}(N)$ and
fixed slack $\varepsilon \in (0, 1)$, e.g. $\varepsilon = 0.10$):

1. **$O(1)$ (Finite-schema sufficiency):** A fixed finite axiom set stays within
   $1 + \varepsilon$ of optimal compression at all scales $N$.
2. **$\Theta(\log N)$ or $\Theta(\mathrm{polylog}\,N)$ (Logarithmic reflection
   growth):** Roughly $O(1)$–$O(\mathrm{poly}(L))$ bits of new structural
   principles are needed as shell depth $L = \Theta(\log N)$ grows.
3. **$\Omega(N^\alpha)$ (Incompressible core):** A constant fraction $>
   \varepsilon$ of quotient classes are linked by high-slack or independent
   identities with no shared low-complexity schema.

---

## 3. Proposed Theorem Plan and Proof Strategies

Separating the problem into four clean milestones yields publishable checked
theorems even before settling the full open problem for `SKJ / H*`:

### Milestone 1: MDL Accounting and Exact vs. Lossy Separation
- **Two-part MDL gain:** Formalize $\mathrm{MDL}(A, U_L) = |A| + c \cdot
  N_{A,t}(L)$ and upgrade `congruence_amplification_exp`
  (`Hstar/EGraph/Advantage.lean`) to show $O(1)$ bits of axiom (`S K K = S K S`)
  yields exponential compression per bit on a $2^n$ family.
- **Shannon / counting lower bound for incompressible cores:** On any family of
  $M$ independent binary equivalence decisions, show by finitary counting
  (Hamming-ball / binomial entropy bound) that achieving distortion $\varepsilon$
  requires $\Omega((1 - H_2(\varepsilon)) M)$ bits of axioms. This makes precise
  what must be ruled out to refute Regime 3.

### Milestone 2: Unbounded-Time $\Pi^0_1$ Upper Bound (Barzdin's Lemma for `BOT`)
- **Statement:** For the $\Pi^0_1$ fragment (`t = BOT` vs. `t ≠ BOT`) on any
  finite shell $U_L$, knowing the single integer
  $m_L = |\{t \in U_L : \mathrm{denoteTerm}\;t \neq \bot\}|$
  ($\le \log_2 |U_L| = O(\log N)$ bits) suffices—with unbounded search time—to
  certify **every** `BOT` term in $U_L$ ($\varepsilon = 0$).
- **Strategy:** Combine `ConvergenceRE` (`Hstar/ConvergenceRE.lean`) with
  dovetailing over $U_L$: once $m_L$ distinct converging terms are witnessed,
  every remaining term in $U_L$ is sound to equate to `BOT`. Contrast this with
  the $\Pi^0_2$ full-equality case, where neither `u = v` nor `u ≠ v` is
  $\Sigma^0_1$.

### Milestone 3: Refuting Regime 1 ($A_\varepsilon^t(N) = \omega(1)$)
- **Realistic target:** Prove $A_\varepsilon(N) \to \infty$ (no fixed finite
  ground set $F$ keeps $N_F(L) \le (1 + \varepsilon) N(L)$) for **ground**
  E-graph closures (`Derives F` with finite $F$), and for **bounded-depth /
  bounded-slack** saturation.
- **Strategy:** Construct a positive-density family of extensional equivalences
  in $U_L$ (or a sequence of pairwise disjoint congruence cones at increasing
  pattern sizes $s_1 < s_2 < \dots$, such as higher-arity $\eta$-laws or
  non-convertible projections) that no finite ground set $F$ of max term size
  $< s_k$ can derive. The key lemma is a **pattern-avoidance / syntactic
  invariant** showing `Derives F` cannot equate $u_k$ and $v_k$ once all terms
  in $F$ are smaller than $s_k$, paired with a density lower bound showing the
  unmerged copies inflate the quotient by a factor $> 1 + \varepsilon$.
- **Caution:** For *unbounded-time* $\mathrm{ZFC} + A$ (schematic axioms),
  refuting Regime 1 requires showing ZFC-independent equalities have positive
  density $> \varepsilon$ in $U_L / H^*$, which is wide open and may be false.
  Keep the theorem statement explicit about the closure model (`Derives F` or
  time-bounded $t$).

### Milestone 4: Attacking Regime 3 (Upper Bounds toward $O(\mathrm{polylog}\,N)$)
- **What is provable unconditionally:** Prove $O(1)$ or $O(\mathrm{poly}(L))$
  schematic axioms already achieve strong shell compression on concrete
  structural sub-relations (building on `Hstar/EGraph/BottomUp.lean`, where a
  single local `K`-redex filter drops the shell growth base from `12` to `11`,
  and `Hstar/Diffusion/FiberEntropy.lean`). Extend this with `J`-idempotence,
  `J`-commutativity, and $\eta$/neutral-wrapper elimination to tighten the
  quotient base further.
- **What is conditional (and why):** Proving $A_\varepsilon^t(N) =
  O(\mathrm{polylog}\,N)$ unconditionally for *all* of `SKJ / H*` at $t =
  \mathrm{poly}(N)$ would rule out any positive-density family of
  hard-on-average / cryptographic equivalences inside $U_L / H^*$—which is
  tightly coupled to open average-case complexity questions (Cryptomania).
  Formalize a **conditional theorem**: if the high-slack residual in $U_L / H^*$
  has density $\le \varepsilon$ outside a family of $O(\mathrm{poly}(L))$
  congruence-amplified schemas, then $A_\varepsilon^t(N) = O(\mathrm{polylog}\,N)$.

---

## 4. Practical Advice for the Lean Formalization

- **Separate the three axes cleanly:** Always keep (1) exact ($\varepsilon = 0$)
  vs. lossy ($\varepsilon > 0$), (2) unbounded time ($t = \infty$) vs.
  time-bounded ($t = \mathrm{poly}(N)$), and (3) ground facts vs. schematic
  axioms as explicit parameters. Conflating any two makes the theorem either
  trivial or hopelessly open.
- **Start with finite counting and `Finset` quotients:** Avoid heavy
  computability machinery until Milestone 2. Milestones 1 and 3 can be stated
  and proved cleanly over `Finset Term`, `DerivesEq`, and cardinality ratios.
- **Watch out for raw vs. quotient density:** Showing a missed pattern occurs
  with density $1$ in *raw* trees $U_L$ is easy, but does not automatically
  imply density $> \varepsilon$ in the *quotient* $U_L / H^*$ (because many raw
  contexts collapse to `TOP` or `BOT`). Build explicit injective context
  embeddings into $U_L / H^*$ (as in `congruence_amplification_exp` and
  `dagEGraph`) when proving quotient-size lower bounds.
- **Reuse existing `Hstar/EGraph` and `Hstar/Diffusion` infrastructure:**
  `Atlas.lean`, `Advantage.lean`, `BottomUp.lean`, `MissRate.lean`, and
  `FiberEntropy.lean` already provide the closure operator, shell counts,
  congruence amplification, and exponential-vs-polylog scaling machinery.
