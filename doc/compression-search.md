# Compression-oracle search

The SKJ calculus uses a substitution combinator (S), a constant
combinator (K), a join combinator (J), and application. Its observation
quotient (H^*) identifies terms with the same contextual convergence
behavior. A representative is a raw term in a behavior class. A
probabilistic context-free grammar assigns a raw production weight to
each term. In a chosen finite syntax space, dividing by the sum of
those weights gives the prior.

## Raw balance and recovery of class transitions

Let (p(x)>0) be the stationary probability of raw state (x), and
let (q(x)) be its class. A deterministic idempotent compressor
preserves the full-support raw law only when it fixes every state.
The same obstruction holds under detailed balance. Even stochastic
jumps directly to a designated representative (c) face a mass
constraint. If each other state jumps to (c) with probability at
least (r), stationarity requires (r(1-p(c))le p(c)).
[MarkovCompression.lean](../Hstar/ForMathlib/MarkovCompression.lean)

A reversible alternative refreshes the raw representative with
probability (r) by sampling (p) conditional on its class. The
remaining probability (1-r) runs the original reversible walk.
Every restriction to a class then has spectral gap at least (r).
If the original quotient gap is at least (lambda>0), the
Jerrum–Son–Tetali–Vigoda bound certifies a raw gap of at least
(min{lambda'/3,lambda' r/(3+lambda')}), where
(lambda'=(1-r)lambda) and (0<r<1). The same refresh scales
off-diagonal quotient flows by (1-r). Refresh can repair reducible
restrictions, while the original class crossings still govern how
rapidly the chain leaves a class. A finite posterior whose loss depends
only on the class has the same conditional extraction law within
that class.
[MarkovCompression.lean](../Hstar/ForMathlib/MarkovCompression.lean) · [MarkovTilt.lean](../Hstar/ForMathlib/MarkovTilt.lean)

A sound deterministic projection after the expansive update preserves
the class of that step's output. This gives the same class process when
the local class transition probabilities are independent of the current
representative. That hypothesis is necessary in general. In a
three-state example, one local step reaches a portal in the source class.
Compressing there resets to the initial representative before the next
step can cross. Two expansive steps per call cross, while compressing
after each step traps the walk.
[MarkovOracleKernel.lean](../Hstar/ForMathlib/MarkovOracleKernel.lean) · [MarkovOracleSchedule.lean](../Hstar/ForMathlib/MarkovOracleSchedule.lean)

## Exponential separation on a finite term family

The large source terms are (K,K,u), where the discarded payload
(u) has (n) editable leaves. The chosen finite syntax space contains
a trail that changes these leaves, one at a time, from (K) to (J).
A final edit changes the retained symbol to (S). The two behavior
classes also contain the compact programs (K) and (S). The compressor
maps each representative to its respective symbol, preserving the
behavior and increasing or retaining grammar weight. This is a
connected leaf-edit trail from the large start to the large target;
the compact target has a different application count.

With the application weight (1/16), the weights of (S,K) equal
to one, and the weight of (J) equal to (1/2), the grammar weight of the
large target divided by that of the large start is (2^{-n}). A stationary
union bound gives probability at most ((t+1)2^{-n}) of hitting either
target by time (t) from the large start. In the reversible walk with
refresh probability (1/2), the probability of surviving (2k) steps
without a hit is at most ((39/40)^k), for any start. The certificate
refreshes into the compact source and edits it to the compact target.

The target test is the negative label of one closed convergence probe.
It applies the candidate to identity, bottom, and identity. If the
likelihood penalizes failure by a factor (exp(-eta)), the posterior
puts more than half its mass on the target when (exp(eta)>5).
For every nonnegative penalty, the tilted local-only walk has exactly
the original first-hit distribution. Every proposed move from outside
the target is neutral or downhill, so its transition probability is
unchanged. The exponential hitting bound therefore persists even
when the target holds most of the posterior mass. This calculation
uses the selected finite syntax space and the original single-leaf
proposal on that space.

The complete syntax space admits an additional one-edit route. Changing
the retained symbol immediately, before marking any payload leaves,
reaches the target class with probability (1/(2(n+3))). The selected
space excludes this representative for (n>0). The same construction
therefore gives an exponential finite-space separation and identifies
the precise shortcut that prevents extrapolating this lower bound
to the complete syntax walk.
[CompressionSeparation.lean](../Hstar/Diffusion/CompressionSeparation.lean) · [MarkovHittingBudget.lean](../Hstar/ForMathlib/MarkovHittingBudget.lean)

## Compressed selector paths and slack

Repeating a semantically redundant join with a term of (m) applications
(n) times produces a term with (m+n(m+2)) applications and the same
behavior. Under the summable grammar condition, its raw weight decreases
by at least a factor of eight per repetition.

For a covered downhill quotient path, let (B) bound each extracted
representative's number of applications and let (w) be a common lower
bound on a reference representative weight. An application slack (s)
gives a selector denominator of at most (4(B+s)+12), before the grammar
partition factor. A negative-log-weight slack (Delta) gives actual
weights at least (wexp(-Delta)), so the product of the two weights in
the selector numerator is at least (w^2exp(-2Delta)). A nonnegative
loss bounded above by (L) on the path charges another factor
(exp(-L)). With the fixed selector and partition factors, the capacity
bound divides this common edge-flow floor by the number of edges. The
certificate needs both wrappers in the syntax space and the corresponding
class equalities.

Bounded slack gives a constant loss in the weight factor. Slack logarithmic
in a scale parameter gives an inverse-polynomial factor. Linear log-weight
slack permits exponential degradation, as the redundant-join family
demonstrates. The result uses explicit extraction certificates rather than
an assumption about how a compressor discovers good representatives.
[CompressionPath.lean](../Hstar/Diffusion/CompressionPath.lean)

## Finite samples and lossy compression

Böhm cover supplies one finite witness per positive training observation
below the target. Their join agrees with all positive labels and, by
soundness, all negative labels. Every monotone patch below the target
weakly decreases the number of sample errors.

Write the description length of a representative of weight (w) as
(K=-log w), using natural logarithms. For empirical loss (ell)
and inverse temperature (eta), the posterior score is
(exp(-K-etaell)). Hypothesis two weakly beats hypothesis one
exactly when (K_2-K_1leeta(ell_1-ell_2)). For a mean empirical
loss, using (eta n) with sample size (n) yields the convention with
summed losses. Two exact sample fits have the same likelihood at every
sample size and temperature, so their posterior order is entirely the
prior order. The exponential hitting obstruction above is a distinct
dynamic statement, even when the target already dominates the posterior.

For every positive distortion tolerance in a subcritical grammar, there
are two ordered behaviors within that tolerance such that mandatory
compression onto the larger behavior removes the true, smaller behavior
after every call. Their distance is strictly positive, so a point target
posterior cannot be recovered on that two-state example. A distortion
bound alone supplies no consistency claim for repeated lossy projections.
Redundant joins let the same example realize any prescribed gain in raw
prior weight while keeping the distortion fixed.
[CompressionLearning.lean](../Hstar/Diffusion/CompressionLearning.lean)

## Cost and irreversible motion

In a renewal model, let (m) be local steps per block and (kappa>0)
the cost of one oracle call in local-step units. Each independent trial
charges the full block and observes success at its end. If its success
probability is (p(m)>0), expected work is
((m+kappa)/p(m)). For (p(m)=1-2^{-m}), two steps beat one exactly
when (kappa>1). At cost two, two steps are the unique optimum over
positive block lengths. A schedule with no calls cannot report success
in this model. The result assumes independent blocks and the stated
success law.

Irreversible motion can shorten hitting without giving mixing. On a
cycle of length (2n), the directed walk has mean hitting time (n)
from the midpoint. Its symmetrized nearest-neighbor walk has mean
(n^2) from the same point. A stationary directed three-cycle also
preserves the relative entropy of every density. For a finite
irreversible kernel, preserving the desired posterior suffices for
nonincrease of relative entropy by convexity. If each macro step includes
an independent posterior redraw with probability (r), the checked
entropy bound after (k) steps is ((1-r)^k) times the initial relative
entropy. The redraw law supplies the quantitative contraction.
[MarkovOracleSchedule.lean](../Hstar/ForMathlib/MarkovOracleSchedule.lean) · [MarkovOracleKernel.lean](../Hstar/ForMathlib/MarkovOracleKernel.lean)

## Reproduction

```sh
lake test
for module in Hstar.ForMathlib.MarkovCompression Hstar.ForMathlib.MarkovHittingBudget \
    Hstar.ForMathlib.MarkovOracleKernel Hstar.ForMathlib.MarkovOracleSchedule \
    Hstar.Diffusion.CompressionLearning Hstar.Diffusion.CompressionPath \
    Hstar.Diffusion.CompressionSeparation
do
    lake env leanchecker --fresh "$module" || exit
done
```

[Test/Headlines.lean](../Test/Headlines.lean) pins the main statements and
their axiom lists. Replay uses Lean's kernel.
