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

## DIV obligations

The specified DIV profile is

```text
DivTrace t args := ∃ n, Succeeds t (TOP^n ++ args).
```

It is proved equivalent to `Converges t`, independently of args. This proves
the two possible observation profiles, but does not yet supply a finite
implementing term.

For a finite DIV implementation, the critical missing result is a fixed-point
approximation theorem for the selected recursive program. The already proved
unfolding equation does not establish that the fixed point is least. A
successful observation must be traced to finitely many unfoldings, ending in
an observable part of the input rather than in an unwarranted recursive
success. This is the next operational proof obligation.

The machine now has verified I/B/W abbreviations, each eliminated by its
finite SK definition. With
`U = W I`, the finite expression

```text
fix f = U (B f U)
```

has a literal head computation to `f (fix f)` in that basis. Tracking the
strict decrease in observation length at each unfolding should permit a
finite-unfolding theorem, then least-fixed-point induction. Each internal
primitive must be proved equivalent to its SK definition and eliminated,
as already done for BOT/TOP; the final witness remains SKJ.

## SEMI and Böhm approximants

SEMI still needs an independent finite construction. The intended route is
to separate failures of `x ≤ I` by finite observations and aggregate the
corresponding error-raising operations while preserving BOT, I, and TOP.
The approximation development must allow a join at every Böhm-tree node;
ordinary deterministic Böhm trees do not suffice.
