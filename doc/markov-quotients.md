# Finite reversible Markov quotients

A finite reversible chain has positive stationary mass \(p(x)\) at each state
\(x\) and transition probability \(K(x,y)\) from \(x\) to \(y\). Its
stationary flow \(c(x,y)=p(x)K(x,y)\) is symmetric. A surjection \(q\) sends
each state to its class. The quotient sums the masses and flows over the
fibers of \(q\). From a class, one step draws a fresh state according to \(p\)
conditional on that class, takes one step of \(K\), and returns the resulting
class. This describes, for example, a walk that samples an expression from an
equivalence class, edits it, and classifies the result.

[`ReversibleChain.quotient_kernel`](../Hstar/ForMathlib/MarkovQuotient.lean)
gives this transition formula, and the quotient is itself a `ReversibleChain`.
[`quotient_comp`](../Hstar/ForMathlib/MarkovQuotient.lean) identifies successive
quotients with the quotient by the composite surjection. An idempotent map
gives a quotient with its fixed points as states.

## Energy and target discovery

The Dirichlet form of two real functions \(f\) and \(g\) is

\[
  \mathcal E(f,g)=\frac12\sum_{x,y}c(x,y)(f(x)-f(y))(g(x)-g(y)).
\]

The sum is over ordered state pairs. For functions on classes,
[`quotient_dirichlet`](../Hstar/ForMathlib/MarkovQuotient.lean) equates the
quotient form with the original form on the functions pulled back along \(q\).

Choose a target set of classes. Let \(h\) and \(H\) solve the original and
quotient first-step equations, respectively. Each solution is zero on its
target and equals one plus its expected value after one transition elsewhere.
In the original chain the target is the union of the chosen classes. Write
\(\mathbb E_p\) for the stationary mean on the original chain and
\(\mathbb E_{q_*p}\) for the mean under its pushforward.
[`hitting_mean_sub_quotient`](../Hstar/ForMathlib/MarkovHitting.lean) proves

\[
  \mathbb E_p[h]-\mathbb E_{q_*p}[H]
    =\mathcal E(h-H\circ q,h-H\circ q).
\]

The theorem takes the two solutions as hypotheses. When they are the finite
expected hitting times, the identity measures the saving in transitions from
a stationary starting draw. For example, take three states with uniform mass.
In both directions, transitions between the first two states have probability
\(1/4\). Transitions from the third state to the first and second have
probabilities \(1/4\) and \(1/2\), respectively, with the same probabilities
in the reverse direction. The remaining probability stays in place. With the
third state as target, the first two hitting times are \(16/5\) and \(12/5\).
Merging those states gives a class hitting time of \(8/3\) and saves \(4/45\)
steps in the stationary mean. Starting from the second state gives an increase
from \(12/5\) to \(8/3\).

To review the statements and replay their proofs with Lean's kernel, run

```sh
lake build Hstar.ForMathlib.MarkovQuotient Hstar.ForMathlib.MarkovHitting Headlines
lake env leanchecker --fresh Hstar.ForMathlib.MarkovQuotient
lake env leanchecker --fresh Hstar.ForMathlib.MarkovHitting
```
