# Optimal refresh for a portal followed by a corridor

The Lean results below are in `Hstar.Refresh`. The model uses one constant
refresh probability $0 < r < 1$ for both stages. Each attempted refresh
costs one step. Let $a$ be the probability of drawing the portal during
refresh, with $0 < a \le 1$. Let $n \ge 2$ be the distance from the
entry vertex to the target on a cycle of circumference $2n$.

## Exact finite experiment

[RefreshTrap](../Hstar/Markov/RefreshTrap.lean) defines `prepend`.
Starting neutral, local motion stays neutral. From the portal, local
motion enters the cycle at the antipode. In either trap state, refresh
draws the portal with probability $a$ and the neutral state otherwise.

Write $H$ and $P$ for the times to enter the cycle starting neutral
and at the portal, respectively. The expected time after a redraw is
$M=(1-a)H+aP$. The first-step equations give
$H=1+(1-r)H+rM$ and $P=1+rM$. Hence $P=rH$ and $ar(H-P)=1$.
In particular, drawing the portal does not guarantee escape on the next
step. Another refresh can discard it. The trap alone is fastest at
$r=1/2$ by the square identity in `trap_minimum`.

[RefreshCorridor](../Hstar/Markov/RefreshCorridor.lean) uses the existing
`cycleChain` and `nonBacktrackingRefreshKernel` with the identity quotient.
At directed distance $d$ from zero on a cycle of circumference $m$, local
motion decreases $d$ by one. Away from zero, refresh chooses uniformly
between $d$ and $m-d$. The theorem `cycle_solution` verifies the first-step
equations for all edges, and `midpoint` evaluates the answer at $d=n$.

The theorem `total_time` realizes both stages on one finite state space.
The hitting time $T$ from neutral is

$$
T(n,a,r)=\frac{1}{ar(1-r)}+\frac{n}{1-r}
 +\frac{n(n-1)r}{(1-r)(2-r)}.
$$

Here hitting times use the project's `OracleKernel.IsHittingSolution`
definition. The lemma `Hstar.OracleKernel.IsHittingSolution.unique`
proves uniqueness whenever a finite solution exists. The experiment
has one-way entry into the cycle. It has no claim of stationarity on
the full state space. The portal mass is a model parameter. Identifying
it for a particular grammar or compression oracle remains separate work.

## Optimal rate and limits

[OptimalRefresh](../Hstar/Markov/OptimalRefresh.lean) uses odds
$u=r/(1-r)$, scaled portal mass $k=an^2$ and reciprocal length $t=1/n$.
The optimal odds are the unique positive solution of

$$
u^2\left[1+k\left(1-\frac{2(1-t)}{(2+u)^2}\right)\right]=1.
$$

The left side increases from zero to at least one on $[0,1]$, so
bisection on that interval suffices for numerical evaluation. The
theorems `optimal_mem` and `optimal_strict` give a rate strictly between
zero and one half that beats every other admissible constant rate.
The proof factors the difference in costs as a squared difference of
odds times a positive factor.

[RefreshPhase](../Hstar/Markov/RefreshPhase.lean) allows $a$ to depend
on $n$. Let $r_*$ and $T_*$ denote the optimal rate and cost. For a finite
limit $c$ of $k$, let $u_c$ solve the displayed equation with $k=c,t=0$.
Define $F(c)=2+1/u_c+u_c+c u_c(1+u_c)/(2+u_c)$.

| Regime as $n$ grows | Optimal rate | Optimal cost | Theorems |
|---|---|---|---|
| $k\to 0$ | $r_*\to 1/2$ | $aT_*\to 4$ | `rare` |
| $k\to c>0$ finite | $r_*\to u_c/(1+u_c)$ | $T_*/n^2\to F(c)/c$ | `critical`, `critical_cost` |
| $k\to\infty$ | $n\sqrt a\,r_*\to\sqrt 2$ | $\sqrt a(T_*/n-1)\to\sqrt 2$ | `frequent` |

The limiting rate is strictly decreasing in $c$ by `critical_decreasing`.
For fixed $a$, `ballistic` gives $T_*/n\to 1+\sqrt{2/a}$. For any fixed
interior rate, `diffusive` gives $T/n^2\to r/((1-r)(2-r))>0$.

## Reproduce

```sh
lake test
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Markov.RefreshTrap
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Markov.RefreshPhase
```
