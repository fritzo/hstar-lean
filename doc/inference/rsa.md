# Rational Speech Acts iteration

Let \(w\) denote a world and \(u\) an utterance. Write \(A(w,u)>0\) for
the likelihood matrix, \(p(w)>0\) for world weights, and \(v(u)>0\) for
utterance weights with the cost discount already included. At
rationality \(\alpha\), the speaker normalizes \(v(u)L(w,u)^\alpha\)
over utterances in a row of the listener \(L\), then the listener
normalizes the speaker values weighted by \(p(w)\) over worlds in each
column.

At \(\alpha=1\), the listener stays in the family obtained by multiplying
the rows of \(A\) by positive factors and normalizing the columns. In the
coordinates given by the logarithms of the row factors, subtract the
coordinate at one reference world to remove the common scale. For any
positive lower and upper matrix entry bounds \(a\) and \(b\), the
oscillation of the difference between two vectors contracts by at most
\((1-a/b)^2\) per full step. Oscillation is the largest coordinate
difference minus the smallest. The family has a unique fixed point, and
iteration converges from every point in it. Different initial likelihood
matrices can select different scaling families. A connected support graph
alone cannot guarantee a positive fixed point on every supported edge.
For the two-by-two matrix with a single zero and equal weights, the
shared utterance's probability \(s\) of the first world updates to
\(s/(1+2s)\) and tends to zero for every \(0<s<1\).
[Checked scaling contraction](../../Hstar/Inference/RSA/Scaling.lean) · [Checked listener equivalence and support example](../../Hstar/Inference/RSA/Listener.lean)

For two worlds and two utterances with equal weights, take a symmetric
listener with diagonal probability \(s\) and off-diagonal probability
\(1-s\). The odds \(s/(1-s)\) are raised to the power \(\alpha\) on each
iteration. At \(\alpha=1\), the symmetric family consists of fixed
points, in different scaling families when their positive odds differ.
For \(\alpha>1\), strictly positive starts with \(s<1/2\) and \(s>1/2\)
converge to the two opposite pure conventions, while \(s=1/2\) stays
fixed. The pure conventions lie on the boundary of the listener simplex.
Every strictly positive fixed listener at this rationality has all
columns equal to the normalized world prior.
[Checked signaling limits](../../Hstar/Inference/RSA/Listener.lean)

## Stability under simultaneous changes of both priors

Fix a finite positive likelihood matrix with entries in \([l,h]\), and
write \(c=1-l/h\). Compare two sets of positive world and utterance
weights. Let \(a,b\) bound the respective oscillations of their log ratios.
These errors ignore multiplication of either measure by a constant.

At rationality one, [update_perturbation](../../Hstar/Inference/RSA/Stability.lean)
propagates a log scaling error \(d\) to at most \(a+c(b+cd)\).
Starting at the literal listeners gives \(d_0\le a\). The invariant bound
in `listener_uniform_error` is therefore
\[
\left|\log\frac{L_k(i\mid u)}{L_k(j\mid u)}
-\log\frac{L'_k(i\mid u)}{L'_k(j\mid u)}\right|
\le \frac{a+cb}{1-c^2}.
\]
It holds for every depth, pair of worlds and utterance.

`listener_joint_limit` allows any sequences of weights converging to
positive limits and any depth schedule tending to infinity. All log odds
converge to those of the fixed listener for the limiting weights. Finite
support ensures eventual simultaneous positivity. This is a deterministic
result applicable on each convergent sample path. Establishing convergence
of a sampling scheme is a separate obligation.
[Sample.listener](exact-inference.md) supplies an almost sure version.

## Order of limits above rationality one

[noncommuting_limits](../../Hstar/Inference/RSA/OrderOfLimits.lean)
fixes uniform weights and varies the starting table. For any
\(\alpha>1\), let \(L_n\) be a symmetric two-world listener with
diagonal odds \(1-2^{-(n+1)}\). All entries are positive. Write \(F\)
for one speaker and listener update and \(D(s)\) for the symmetric
table with diagonal probability \(s\). Then
\[
 \lim_{k\to\infty}\lim_{n\to\infty} F^k(L_n)=D(1/2),\qquad
 \lim_{n\to\infty}\lim_{k\to\infty} F^k(L_n)=D(0).
\]
For each fixed depth, [discrete convergence](discrete-approximation.md)
gives the mixed listener. Each fixed starting table instead has diagonal
odds below one, so iteration selects the opposite convention. This rules
out uniform convergence in depth for these perturbations of the starting
table. The stability bound above concerns perturbations of the weights
at a fixed likelihood matrix.

## Deleting support

[truncation_uniform](../../Hstar/Inference/RSA/Truncation.lean) compares a
finite positive table with any nonempty rectangular subtable at rationality
one. Retained weights are unchanged. Let \(R_W,R_U\) be the omitted world
and utterance weights divided by the respective retained weights. For
entries in \([l,h]\) put \(c=1-l/h\). The absolute log odds error for
any two retained worlds and retained utterance at any depth is at most
\[
 (h/l)^2\frac{R_U+cR_W}{1-c^2}.
\]

A half step contracts the incoming oscillation by \(c\) and adds at most
\((h/l)^2\) times the omitted-to-retained ratio on the axis being summed
out. One factor of \(h/l\) controls the matrix entries and one controls
the scaling multipliers relative to the prior. Applying two half steps
gives the bound. For equal work, removing the same amount of tail ratio
on the utterance axis improves this certificate more. The estimate
can be loose when the likelihood range is wide. It concerns odds on
the retained set and does not bound the probability of omitted worlds.

## Against a countably infinite reference

[discrete_uniform](../../Hstar/Inference/RSA/DiscreteTruncation.lean)
gives the same bound for strictly positive summable priors on countable
world and utterance spaces when \(0<l\le A(i,j)\le h\le1\). The tail
costs use the true omitted mass on each axis. For normalized priors a
cache of mass \(m\) has ratio \((1-m)/m\).

To use this as a stopping rule for log odds tolerance \(e\), grow the
two caches until
\[
 R_U+cR_W \le e(1-c^2)(l/h)^2.
\]
Include the queried worlds and utterance. The same certificate works
even if reasoning depth is chosen after inspecting the cache.

The proof holds the cache fixed, embeds it into larger finite tables,
then applies fixed-depth convergence to those tables. The estimate
survives the limit because its right side is independent of depth and
of the larger table. Scores that approach zero without a uniform floor
are covered only by the [fixed-depth result](discrete-approximation.md).

## Review

```sh
lake build Hstar.Inference.RSA.DiscreteTruncation Hstar.Inference.RSA.OrderOfLimits
lake env leanchecker --fresh Hstar.Inference.RSA.DiscreteTruncation
lake env leanchecker --fresh Hstar.Inference.RSA.OrderOfLimits
```
