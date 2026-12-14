# Skew balance and replica exchange

The Lean declarations below are in the `Hstar` namespace.
All state spaces are finite. A stationary law gives a distribution that
one step preserves. It need not be the limiting law from every start.
In particular, the deterministic phase bit alternates forever.

## Review order

1. [SkewBalance](../Hstar/Markov/SkewBalance.lean) packages a positive
   probability mass, a mass-preserving involution and a stochastic kernel.
   In `SkewReversibleChain.stationary`, reindexing a reversed row by the
   involution gives the stationary column sum. The constructors `mix` and
   `sandwich` take a second balance proof for the same mass and reversal.
   For a reversible step commuting with reversal, ordinary detailed balance
   followed by commutation supplies that proof. The constructor `tensor`
   allows different laws on the two factors.
2. For a reversal-invariant loss, `guided_accepted` computes the accepted
   flow and `guided_stationary` identifies the tilted law. Rejection sends
   the chain to its reversed state. In particular, a target-only loss
   on directed edges generally fails the invariance hypothesis. The grammar
   sampler tilts the vertex chain before lifting it.
3. [ParallelTempering](../Hstar/Markov/ParallelTempering.lean) uses
   `Fin (n + 1)` to index a ladder with `n` gaps. The temperatures can be
   any real inverse temperatures, including an increasing sequence.
   A phase proposes one adjacent exchange per selected pair. It rejects
   unsupported states and applies the Metropolis rule using the product
   mass. `sampler_stationary` assumes only stationarity of each local
   update. `tempered_stationary` specializes to reversible local steps.
4. [FlatExchange](../Hstar/Markov/FlatExchange.lean) proves
   `ParallelTempering.flat_phase_advance` for identical replica chains.
   The starting site and current matching determine the direction.
   [Ladder](../Hstar/Markov/Ladder.lean) gives explicit solutions
   `alternating_solution` and `random_solution` of the hitting equations.
   For any solutions, `flat_round_trip` sums the two legs in coordinates
   measured from each departure endpoint. Starting aligned, the tag
   traverses `n` gaps, waits one phase and returns in `n` phases.
   Independent fair choices of even or odd matching take `2n(n + 1)`
   phases in expectation. Both counts stop on return, before another wait.
5. [UnifiedSampler](../Hstar/Diffusion/UnifiedSampler.lean) proves
   `Diffusion.GrammarWeights.unifiedSampler` for a finite nonempty syntax
   slice of a probabilistic context-free grammar and a surjective class map.
   The joint law is a fair bit times the product of the tilted edge flows.
   Projecting an edge to the class of its target recovers the corresponding
   tilted quotient mass. Relative entropy decreases weakly for a complete
   update. The class-exit estimate applies to two consecutive local updates,
   with refresh probability strictly between zero and one. A swap between
   updates can replace the state at a fixed temperature. The `turnGain`
   comparison applies to the unrefreshed local motion.
6. [SkewVariance](../Hstar/Markov/SkewVariance.lean) proves
   `SkewReversibleChain.variance_gain` for the reversible comparator
   obtained by averaging stationary flow with its transpose. If that
   comparator has finite variance rate for an observable, the original
   chain does too. The difference is twice the comparator's Dirichlet
   energy of the difference of the two Poisson solutions. This also applies
   to `guided` and to the source/target-symmetric `skewRefresh`. The
   one-sided target refresh in the grammar sampler uses stationarity alone.

## Reproduce

Run `lake test` to build and verify the pinned statements and axiom lists.
For independent kernel replay including imports, run one module at a time.

```sh
lake build
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Diffusion.UnifiedSampler
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Markov.FlatExchange
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Hstar.Markov.SkewVariance
```
