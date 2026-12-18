# Critical temperature after marginalizing syntax

At the critical point for random syntax, a single universal equation
$K x y = x$ suffices to give a strict gap in the Rényi critical exponent.
Every finite set of ground equations that leaves infinitely many classes
preserves the original exponent. Both statements are checked in Lean.

## Ensemble and geometry

Use the positive weights of a probabilistic context-free grammar (PCFG) on
the three combinators $S,K,J$ (substitution, constant, join) and application.
Write $a$ for the application weight, $k$ for the weight of $K$, and $\ell$
for the sum of the three leaf weights. Let $w(t)$ be the product of the
production weights in a finite term $t$. Assume $4a\ell\le 1$, so the total
weight $Z=\sum_t w(t)$ is finite. Equality is raw criticality.

For a behavior $b$ in the contextual observational quotient H\*, define

$$
m(b)=Z^{-1}\sum_{t\in b}w(t),\qquad
F(s)=\sum_b m(b)^s,\qquad s_c=\inf\{s:F(s)<\infty\}.
$$

Marginalize over the whole fiber before taking a power. A shortest description
keeps just the largest term weight and gives a different threshold. The
semantic temperature is $T=1/s$ for positive inverse temperature $s$.
A convergent power sum gives $T_c=1/s_c\ge 1/s$ (infinite if $s_c=0$).

[PushforwardZeta.lean](../Hstar/Diffusion/PushforwardZeta.lean) identifies
$s_c$ with the exponential growth rate of the number of behaviors whose
surprisal $-\ln m(b)$ is at most a given budget
(`tendsto_log_surprisalCount_div_real`). Thus an upper bound on volume
entropy gives a lower bound on critical temperature. See also
[fiber entropy and criticality](fiber-entropy-conjectures.md#sum-product-zeta-and-the-cold-limit).

### Changing the base grammar

With normalized binary mass $p$ and fixed conditional production weights,
a tree with $n$ leaves has a factor $(1-p)[p(1-p)]^{n-1}$.
After conditioning on a finite tree the factor $1-p$ cancels. The
distribution is invariant under $p\mapsto 1-p$, including after any
deterministic quotient. Sweeping the binary/nullary ratio $p/(1-p)$
therefore gives the same distribution at reciprocal ratios. The semantic
temperature above varies the power of an already marginalized distribution.

## Obstruction for finite ground equations

[GroundCongruence.lean](../Hstar/Diffusion/GroundCongruence.lean) defines a
`GroundPresentation`. Evaluation is onto and identifies two terms exactly
when the given finite set of closed equations relates them by congruence.
This includes arbitrary contexts but no substitution for variables.
An equality graph used this way presents a possibly infinite algebra.
A finite carrier itself has finite power sums for every positive exponent.

Take the maximum depth of either side of any equation, or zero for the empty
presentation. Call a class **outside** if all its representatives exceed
this depth. Only finitely many classes are inside. If either child is
outside, no ground equation can change the root application, even after
rewrites of the children. The parent is outside and determines both child
classes (`eval_app_iff`, `outside_app`, `app_inj`).

At raw criticality $a Z=1/2$. For child classes $i,j$ with at least one
outside, [GroundCriticality.lean](../Hstar/Diffusion/GroundCriticality.lean)
proves $m(i j)=m(i)m(j)/2$ by a bijection of fibers (`mass_app`).
For $s<1$, set $d(i)=m(i)^s-m(i)$ outside and zero inside. Suppose
$D=\sum_i d(i)$ is finite. On the injective part of application,

$$
2d(i j)\ge (m(i)+d(i))(m(j)+d(j))-m(i)m(j).
$$

The right side vanishes for two inside children. Summing over finite
squares of classes and passing to the limit gives
$2D\ge (1+D)^2-1$, hence $D=0$. An infinite quotient has an outside
class and its self-application has mass strictly between zero and one.
This contradicts $D=0$. Conversely $m(i)^s\le m(i)$ for $s\ge1$.

The exact theorem is `GroundPresentation.summable_mass_rpow_iff`.
Consequently, any sequence of these infinite ground quotients has constant
critical exponent one, even if it captures progressively more equalities.

## A strict gap from erasure

The following declarations live in `Hstar.Diffusion.GrammarWeights`.
[Description.lean](../Hstar/Diffusion/Description.lean) proves
`summable_pushforward_of_description`. A positive score $q(t)$ bounded
above by the unnormalized mass $Z m([t])$ of the class $[t]$ gives, for
$s\le1$,

$$
Z^s F(s)\le\sum_t w(t) q(t)^{s-1}.
$$

Indeed the exponent $s-1$ reverses the comparison, and within each fiber
the weights sum to exactly its mass. This permits ambiguous descriptions.

[KPruning.lean](../Hstar/Diffusion/KPruning.lean) uses
$q(t)=w(\operatorname{pruneK}(t))$. The procedure drops both applications
in a visible $K x y$ and recurses on $x$. Otherwise it descends through
application. It need not revisit a redex exposed by recursion.
`Hstar.Term.pruneK_denote` proves preservation of behavior.

Let $W_n$ be the right side of the score inequality restricted to depth at
most $n$. Write $A=a^s$, $L=\sum_i w(i)^s$ over primitive leaves $i$,
and choose an upper bound $v$ and a slope $c$. Define

$$
D=A^2 k^s v-2a^2 k\ell.
$$

A sufficient certificate (`PruneBound`) consists of five inequalities

$$
L\le v,\qquad 0\le c\le Av,\qquad cAv\le D,\qquad
L+Av^2\le v+c(v-L).
$$

For a fixed left child, the ordinary upper bound uses $Av$ times its
score integrand. For a left child $K x$, the unused right argument
contributes at most $Z\le2\ell$. This saves at least $D$ times the
integrand of $x$. At depth $n+1$ with $n\ge1$, summing those savings
gives at least $D W_{n-1}\ge c(W_n-L)$ since $W_n-L\le AvW_{n-1}$.
At $n=0$ the required saving is zero. Thus induction gives

$$
W_{n+1}\le L+(Av-c)W_n+cL\le v.
$$

[CriticalityGap.lean](../Hstar/Diffusion/CriticalityGap.lean) gives two
ways to use the certificate.

* At $s=1$, take $d=ak\ell/2$, $v=2\ell+d$ and $c=a^2kd$. All inequalities
  are strict, so continuity gives a certificate below one
  (`exists_pruneBound`). Thus `sCrit_lt_one` and `summable_entropy` hold
  throughout $4a\ell\le1$, including nonuniform positive leaf weights.
  At equality raw expected leaf count is infinite and semantic Shannon
  entropy is finite.
* For $a=1$ and each leaf weight $1/12$, the normalized grammar chooses
  application with probability $1/2$ and each leaf with probability $1/6$.
  Lean checks $s=49963/50000$, $v=523/1000$, $c=366/100000$ using bounds
  on the exponential. Hence `uniform_critical_sCrit_le` gives
  $T_c\ge50000/49963$. The certificate gives a one-sided bound.

## Searching for a certificate

[pruning.py](../scripts/criticality/pruning.py) takes rational production
weights. Its default is the uniform critical grammar. The second example
doubles the weight of $K$ relative to each other leaf.

```sh
python3 scripts/criticality/pruning.py
python3 scripts/criticality/pruning.py --app 1/2 --leaves 1/8 1/4 1/8
python3 -B -m unittest discover -s scripts/criticality
```

The script searches dyadic exponents (fractions with power-of-two
denominators) by bisection. For each exponent it encloses each power
by repeated integer square roots with outward rounding. It scans a grid
of $v$ values and rounds $c$ down from the two slope constraints.
The step inequality uses upper bounds for $A$ and $L$ on the left and a
lower bound for $v-L$ on the right. The saving inequality uses an upper
bound for $cAv$ and a lower bound for $D$. A failed search has no
implication for divergence or optimality.

| Grammar | Exponent found | Lower bound on temperature |
|---|---:|---:|
| Uniform | $16763279/16777216$ | $16777216/16763279$ |
| More weight on $K$ | $8371403/8388608$ | $8388608/8371403$ |

These particular witnesses are checked by Python arithmetic. The separate
Lean proof above uses simpler constants. The difference between two
lower bounds alone cannot order the true temperatures.

## Further computation

A finite inspection policy could recognize classes of functions known to
erase arguments. Marginalize the erased syntax and merge identical outcomes
before taking powers. For inspection state $i$, let $p_{ir}$ be the mass of
outcome $r$ and $n_{irj}$ its number of independent remaining calls in state
$j$. For a disjoint recursive description grammar the power sums obey
$P_i(x)=\sum_r p_{ir}^s\prod_j x_j^{n_{irj}}$, where $x_j$ is the power
sum in state $j$. A nonnegative vector $v$ with $P(v)\le v$ bounds
iteration from zero. A duplicated argument must retain one shared sample.
A proof of coverage, independence and semantic preservation is needed
before such a system can certify a quotient bound.

Open questions include how to choose inspections, how to certify their
coefficients efficiently, and whether the infimum of the resulting exponent
bounds equals $s_c$. The finite-ground result shows why approximation of
individual probabilities alone would be insufficient.

## Literature

* Gardy and Woods, [And/or tree probabilities of Boolean functions](https://danielegardy.github.io/SourcesPubli/gardy-woods05.pdf),
  study distributions on functions obtained by summing over expressions.
  Broutin and Mailler, [And/or trees](https://arxiv.org/abs/1510.06691),
  Proposition 4.5, prove exponential tails for trimmed random Boolean trees
  under branching assumptions. Their trimming argument inspired the erasure question.
* Klinkenberg et al., [Generating Functions for Probabilistic Programs](https://arxiv.org/abs/2007.06327)
  and [Exact Probabilistic Inference Using Generating Functions](https://arxiv.org/abs/2302.00513),
  develop symbolic distribution transformers and inference. Chen et al.,
  [Does a Program Yield the Right Distribution?](https://arxiv.org/abs/2205.01449),
  address verification of output distributions.
* Kovačević, Stanojević and Šenk, [Some Properties of Rényi Entropy over
  Countably Infinite Alphabets](https://arxiv.org/abs/1106.5130), study the
  critical exponent used here.
* Bendkowski, [Normal-order reduction grammars](https://arxiv.org/abs/1603.01758),
  constructs unambiguous grammars for fixed reduction counts.
  Winkler and Katoen, [Certificates for Probabilistic Pushdown Automata via
  Optimistic Value Iteration](https://arxiv.org/abs/2301.08657), study
  certificates for positive polynomial systems.

## Review

```sh
lake build Hstar.Diffusion.CriticalityGap Hstar.Diffusion.GroundCriticality
lake env leanchecker --fresh Hstar.Diffusion.CriticalityGap
lake env leanchecker --fresh Hstar.Diffusion.GroundCriticality
lake test
```
