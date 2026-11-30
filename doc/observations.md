# Concrete finite observations

`Hstar/Observation.lean` defines a head machine for S, K, J, application, and
instrumented BOT/TOP. A successful computation reaches TOP after finitely
many steps. J may select either branch when supplied with two arguments.
Argument positions retain nondeterministic terms until they are used, so
duplicated arguments may support different successful branch choices.

Convergence means success after finitely many TOP arguments. This agrees
with existence of some successful argument stack: syntactically increasing
every argument to TOP preserves success.

## Proved results

The following results concern the concrete machine, with no calculus axioms
added as Lean axioms:

- Contextual comparison is a precongruence.
- An unobservable term is contextually equivalent to BOT. The simultaneous
  replacement proof handles duplication by S.
- Inclusion of head-success profiles implies contextual comparison.
- Comparison of solvability profiles is equivalent to contextual comparison.
  A solvability profile permits finitely many extra TOP arguments after a
  test stack. This context lemma yields order extensionality.
- S/K contraction and expansion preserve contextual observations.
- The observational quotient is a nontrivial bounded join-semilattice.
  Application is monotone and distributes over joins in function position.
- The quotient instantiates the algebraic interface used by the candidate
  lemmas. In particular, it gives a concrete setting for the copy/join bug.
- Ω is unobservable and represents BOT. Θ J represents TOP. Every
  instrumented code is contextually equivalent to a finite closed SKJ term.

The observation definition follows the solvability probes used in the earlier
Coq development. The presentation uses head computations rather than Coq's
separate probing and contextual approximation relations. An explicit
comparison theorem with that implementation has not been proved.

## DIV: proved

The specified DIV profile is

```text
DivTrace t args := ∃ n, Succeeds t (TOP^n ++ args).
```

It is proved equivalent to `Converges t`, independently of args.

`Hstar/LeastFixedPoint.lean` now proves leastness of a finite fixed-point
implementation by induction on successful observations. This suffices for
the finite DIV implementation, without assuming a domain-theoretic
approximation theorem.

The machine now has verified I/B/W abbreviations, each eliminated by its
finite SK definition. With
`U = W I`, the finite expression

```text
fix f = U (B f U)
```

has a literal head computation to `f (fix f)` in that basis. The strict
decrease in observation length proves least-prefixed-point induction.
Every internal primitive is equivalent to its SK definition and is eliminated
from the final witness.

`Hstar/DefinableClosure.lean` implements the corrected closure

```text
V a x = fix (B (J x) a) = μy. x ⊔ a y.
```

`Hstar/Div.lean` proves that the finite term `DIV = V K` is a closure with
fixed points exactly BOT and TOP, independently of A. Leastness gives
`DIV BOT = BOT`. For observable x, the inequalities `x ≤ DIV x` and
`K (DIV x) ≤ DIV x` imply that x lies below every finite application of
DIV x, so DIV x has the universal solvability profile of TOP.

The complete waypoint is exported as
`Hstar.Observation.Behavior.div_definable`. A broader finite-Böhm-approximation
theorem remains open and is still needed for the proposed SEMI proof.

`Hstar/FixedPointApproximation.lean` additionally proves finite unfolding in
every context: `Converges (C[fix f])` iff it holds for `C[f^n BOT]` for some
finite n. The observation length bounds the necessary unfolding depth,
including simultaneously replaced and duplicated occurrences.

## SEMI and Böhm approximants

SEMI still needs an independent finite construction. The intended route is
to separate failures of `x ≤ I` by finite observations and aggregate the
corresponding error-raising operations while preserving BOT, I, and TOP.
The approximation development must allow a join at every Böhm-tree node;
ordinary deterministic Böhm trees do not suffice.

`Hstar/Archive/Separation.lean` supplies the exact observational starting point:
if `t ≰ I`, there are a finite stack `args` and a first argument x such that
`t x args` is solvable but `x args` is unobservable. This still permits arbitrary
trace arguments; obtaining a canonically generated probe is the open part.

`Hstar/LambdaKappa.lean` supplies scoped de Bruijn source syntax, compilation
to finite SKJ, and the binder application laws. Its finite normal forms allow
joins throughout. No completeness or normalization theorem is yet claimed
for that syntax.

`Hstar/LambdaSubstitution.lean` proves semantic correctness of capture-avoiding
renaming, substitution, and source beta computation.
`Hstar/Bohm.lean` implements finite Böhm trees and a fuel-bounded normalizer.
Every resulting tree compiles to a finite normal source term, and its
interpretation lies below the original source. Approximation completeness
and the canonical-probe separation theorem remain open.

`Hstar/Head/Check.lean` and `Hstar/Head/CheckArity.lean` implement the first
finite SEMI component. Put

```text
raise x = K x              lower x = x TOP
pull x  = K x ⊔ DIV        push x  = x BOT
L f = lower ∘ f ∘ raise    P f = push ∘ f ∘ pull
H = V (L ⊔ P).
```

Both section/retraction equations hold exactly. H fixes BOT, I, and TOP.
For every positive n, H raises `λf. Kⁿ f` and `λf. f BOTⁿ` to TOP.
It also raises `λf. Kⁿ⁺¹ (f BOTⁿ TOP)` to TOP, allowing a detected error
to be bubbled outward. The proofs use n+1 raise/lower checks and one
pull/push check in the appropriate order. Higher-type conjugation and the
full SEMI fixed-point classification remain open.

## Recursive generated pairs: soundness proved

`Pair/Enumeration.lean` and `GeneratedPairs.lean` now construct a finite term
`Term.generatedPairs`. Its bases, in retraction-first order, are

```text
(I,I), (BOT,TOP), (DIV,BOT), (W,joinArgs), (C,C),
(lower,K), (push,pull).
```

The recursion closes these under precomposition, postcomposition, and pair
composition. Pre/postcomposition also generates the dissertation's
higher-type conjugation. Finite unfoldings equal explicit finite joins of
Church pairs. Operational approximation proves that the recursive term is
their supremum, also when applied to an arbitrary callback. This last fact
is proved from finite observations; it does not presume that arbitrary
callbacks distribute over joins in their arguments.

Every generated pair satisfies `r ∘ s ≤ I`. The resulting theorem
`generatedPairs_le_admissible_bound` is the soundness half of A's exact
supremum specification. Its missing completeness half is

```text
r ∘ s ≤ I  →  ⟨r,s⟩ ≤ generatedPairs.
```

`Semi/Candidate.lean` uses this aggregate to define

```text
semiStep f = generatedPairs (λr s. r ∘ f ∘ s)
semiCandidate = V semiStep.
```

The finite candidate is extensive and idempotent and fixes BOT, I, and TOP.
It dominates H and hence inherits all the verified arity and bubbling
theorems. This uses only the generated family's soundness, independently of
A's missing completeness theorem. The remaining SEMI obligation is to
exclude any other fixed points by canonical Böhm-tree separation.

`Semi/Join.lean` proves that every generated retraction and section preserves
binary joins. Conjugation inherits this property in its input, as does the
aggregate action. The corrected closure construction V preserves it by
leastness. Consequently the finite SEMI candidate preserves binary joins,
as required for handling finite joins in the separation argument.

## Uniform head information

`Head/Exposure.lean` replaces TOP probes by distinct symbolic variables and
replays a successful head computation until it reaches a genuine TOP or one
of those variables. The replay is sound at every semantic environment,
including S/W duplication and J branch choices. Replacing the residual
arguments by BOT then yields `converges_head_bound`: some positive finite
arity uniformly exposes either TOP or a selected input applied to finitely
many BOT arguments. This proves a head-approximation result, independently
of the unfinished full Böhm-normalization completeness theorem.
