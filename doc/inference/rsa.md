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

## Review

```sh
lake build Hstar.Inference.RSA.Listener
lake env leanchecker --fresh Hstar.Inference.RSA.Listener
```
