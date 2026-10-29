# Observational Böhm approximation: exact remaining lemma

## Proved pieces

`HeadExposure.lean` exposes a successful computation symbolically, with a
head variable or TOP as result. Its soundness is uniform over environments.

`HeadReplay.lean` strengthens this to a specified observation under arbitrary
closed arguments. It retains a successful residual computation, with no
greater fuel. Fuel strictly decreases unless the source was already a
variable or the result is TOP. This keeps the demands on residual arguments;
replacing them all by BOT would lose those demands.

`HeadReadback.lean` abstracts the symbolic variables and compiles the result
to finite closed SKJ. `head_readback_probe` proves that any solvability probe
of t also succeeds on one such head form below t. This is a head-normal-form
approximation: its arguments can still contain arbitrary computations.

`ObservationContinuity.lean::context_profile_cover` lifts directed head-profile
covers to arbitrary program contexts, including duplicated occurrences.

`BohmApproximation.lean` proves that finite normal approximants below a term
are nonempty and directed. Their finite joins remain normal, with joins
allowed at every tree node. It proves full contextual approximation and
order density **conditional on** the next head-cover property.

## Remaining critical lemma

The exact proposition `BohmHeadCover` is

```text
∀ t args, Probe t args →
  ∃ b : Bohm 0,
    denote b ≤ ofCode t ∧ Probe (ofTerm b.compile) args.
```

No proof, axiom, or placeholder supplies this proposition. Given it,
`context_bohm_approx_of_head_cover` already proves

```text
Converges C[t] →
  ∃ b : Bohm 0, denote b ≤ ofCode t ∧ Converges C[compile b].
```

Thus the missing approximation step is normal readback of head arguments,
not another context lemma or merely soundness of a fuel-bounded normalizer.

## Next proof obligation: simultaneous finite demands

The replayed head result has a variable applied to residual open expressions.
The closed argument interpreting that variable can inspect and duplicate
these expressions. Recursive readback must preserve all finitely many
demands in the original successful computation, under their binders.

The intended argument is induction on that computation, using the residual
fuel bound from replay. Repeated demands on the same argument must be
combined by finite joins of normal approximants. Abstracting the binders is
already verified by `Expr.abstractAll_apply` and `Expr.abstractAll_le`.

The simultaneous-demand reconstruction has **not** been proved. In
particular, semantic soundness alone does not show that trimming an argument
retains its successful observation, and a new compiled computation need not
have the same runtime fuel as the source. The induction must retain the
source demand derivation and track substitution/duplication explicitly.

## Consequence for A once approximation is available

For a successful observation of an admissible pair `(r,s)`, approximate r in
that context while keeping s fixed, then approximate s while keeping the
chosen normal r₀ fixed. Monotonicity of composition preserves admissibility:

```text
r₀ ≤ r, s₀ ≤ s, r ∘ s ≤ I  →  r₀ ∘ s₀ ≤ I.
```

This reduces the observed behavior to an admissible finite normal pair.
The remaining, independent completeness question is how to cover its finite
observations by generated pairs. It is sufficient to find a generated
witness for each observation; a single finite generated join dominating the
entire finite normal pair is a stronger statement and is not inferred from
finiteness of its syntax.
