# The argument hidden in a callback

The combinator `A` extracts a least argument from an arbitrary callback
satisfying one condition on constants. [ArgumentAdjoint](../Hstar/Oracle/ArgumentAdjoint.lean)
proves the exact equivalence in the completed program order.

```
E x p = p x                         E = C I
M h   = A (C B h)                   M = A ∘ C B

h ≤ E x     iff     h ∘ K ≤ I  and  M h ≤ x
M (E x) = x
```

Here `I` is identity, `K y` the constant program returning `y`,
`B` composes functions and `C` exchanges arguments. Information order
is `≤`, with extremes `BOT` and `TOP`. The pair binder `A` joins
the results of its callback on every pair `r,s` satisfying
`r ∘ s ≤ I`. In particular `M h` is the join of `r (h s)` over
exactly those pairs.

The condition `h ∘ K ≤ I` is equivalent to `h ≤ E TOP`. So after
restricting callbacks to that interval, `M` is left adjoint to `E`.
This differs from [double annihilation](double-name.md), which adds the
nonzero detector to evaluation and has no program decoder.

## Why the converse works

The hard direction is to deduce `h p ≤ p x` from the two inequalities.
The proof first works with finite normal Böhm trees below `h`, then
covers every finite observation. It keeps all uses of the input shared.

* **Head shape.** The constant test implies strictness. Thus under
  any leading abstractions each surviving head is the callback input
  `p`. After feeding a list of arguments `ys`, such a branch returns
  `p (a p)` applied to a list `us p`. The length of `us p` equals
  that of `ys`. Otherwise sufficiently long constant functions would
  compare at two different arities. This is `no_change` in
  [ArgumentSpine](../Hstar/Oracle/ArgumentSpine.lean).
* **Trailing arguments.** For every `y`, applying `y` to `us p`
  gives a result below its application to `ys`. To see this, replace
  the callback input by a constant whose value joins two terms. One
  delays the answer of `y` after the original arguments. The other
  ignores those arguments and approaches `TOP` along the chain from
  [Transfer](../Hstar/Oracle/Transfer.lean). Feed enough copies of
  `BOT` to kill the second summand and recover the first answer.
  Monotonicity and continuity let the argument computations see any
  input. See [ArgumentDelay](../Hstar/Oracle/ArgumentDelay.lean) and
  `tail_bound`.
* **First argument.** Use the same large summand, now joined with a
  function delaying its input until after the original arguments and
  padding. Reading at those arguments followed by the padding is an
  exact left inverse. This is an admissible pair. The bound on `M h`
  therefore implies `a p ≤ x`. See
  [ArgumentBound](../Hstar/Oracle/ArgumentBound.lean).
* **Assembly.** [ArgumentEnvironment](../Hstar/Oracle/ArgumentEnvironment.lean)
  represents all head arguments as functions of the same input.
  [ArgumentTree](../Hstar/Oracle/ArgumentTree.lean) checks the proof
  through joins and binders. The final passage to completed values
  uses approximation from below. In particular the extracted bound
  `x` need never have a finite name.

Run `lake build Hstar.Oracle.ArgumentAdjoint`.
