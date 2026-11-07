# Proof tasks

Self-contained proof obligations, ready to hand to a proof agent. Each entry
states the exact Lean target, why it matters, known tools, and when it is
done. Follow [AGENTS.md](../AGENTS.md) for the proof workflow.

## Join-preserving functions commute with A

**Status:** conjecture, believed true; not yet attempted in Lean.

### Target

Add to `Hstar/AReduction.lean` (or a new module importing it), in namespace
`Hstar.Observation.Behavior`:

```lean
/-- A join-preserving function commutes with the type constructor A. -/
theorem aBind_preservesJoin_comm (f g k : Behavior) (hg : PreservesJoin g)
    (hk : ∀ r s, app (app k r) s = app g (app (app f r) s)) :
    app g (app aConstructor f) = app aConstructor k
```

Here `PreservesJoin g` is `∀ x y, app g (x ⊔ y) = app g x ⊔ app g y`
(`Hstar/SemiJoin.lean`), and k is the callback `λr s. g (f r s)`, supplied
extensionally as in `aBind_head`. No strictness of g is assumed: the set of
admissible pairs is nonempty, so only nonempty joins occur.

In Pomagma's notation the statement is

```text
g (A f) = ABIND r s. g (f r s)        whenever g (x | y) = g x | g y.
```

### Motivation

`pomagma/theory/a.theory` has only the inequality
`ABIND r s. g (f r s) ⊑ g (A f)` for arguments, because A does not commute
into arbitrary argument contexts (`aBind_duplicate_strict`). If this theorem
holds, every raw polynomial cast T satisfies the equation
`T (A f) = ABIND r s. T (f r s)`. That would give a sound new
`types.theory` rule for each of DIV, SEMI, BOOOL, BOOX, MAAYBE, SUUM, and
PROOD. One consequence is `PROOD A = A`, which is still undecided in
Pomagma's SKJA database: A is the join of the pairs ⟨r,s⟩, and PROOD fixes
each of them.

### Proof sketch

- **(≥)** This direction needs only monotonicity. Use
  `aConstructor_head_le_iff k [] _`. For each admissible pair,
  `app (app k r) s = app g (app (app f r) s) ≤ app g (app aConstructor f)`
  by `app_mono` and `aBind_instance_le f [] h`.
- **(≤)** This direction needs continuity and join preservation.
  1. Admissible pairs are not directed (`admissible_pair_sup_counterexample`
     in `Hstar/PairJoinObstruction.lean`). Use instead the directed family of
     *finite joins* of instances, `f r₁ s₁ ⊔ … ⊔ f rₙ sₙ` with n ≥ 1.
  2. By `aConstructor_head_trace_iff`, every probe of `A f` is a probe of
     one instance, so this family covers the probes of `A f`.
  3. Apply `context_profile_cover` (`Hstar/ObservationContinuity.lean`).
     Every convergent observation of `g (A f)` then factors through one
     finite join.
  4. By induction on n using `hg`,
     `g (⊔ᵢ f rᵢ sᵢ) = ⊔ᵢ g (f rᵢ sᵢ) ≤ A k`. Each summand is bounded by
     `aBind_instance_le k [] hᵢ`, rewritten with `hk`.
  5. Pass between observations and order with `traces_le_iff`
     (`Hstar/ObservationCompletion.lean`).

The work is in steps 3 and 5: moving from `Behavior` and `Code`
representatives to the `Context`/`Probe` interface of
`context_profile_cover`. Look for an existing lemma that already packages
"continuity of application in its argument" before building one.

### The hypothesis is needed

Without `PreservesJoin g` the equation fails. `aBind_duplicate_strict`
proves `A (λr s. ⟨⟨r,s⟩,⟨r,s⟩⟩) < ⟨A, A⟩`, which is the instance
`g p = ⟨p, p⟩` with f the pairing callback `λr s. ⟨r,s⟩`. Keep this as a documented
counterexample next to the new theorem.

### Corollaries to prove alongside

1. For every finite signature `arity`, use `raw_preservesJoin arity`
   (`Hstar/PolynomialTypes.lean`) or `Cast.preservesJoin_all`:
   `app (raw arity) (app aConstructor f) = app aConstructor k` under the
   corresponding `hk`.
2. `app rawProod aConstructor = aConstructor`. Write A as `A (λr s. ⟨r,s⟩)`
   by η and the head law, then use `ProodNatural.pair` and
   `ProodNatural.fixed` pointwise in each pair (`Hstar/AlgebraicCasts.lean`).

### Done when

- Both theorems check with no `sorry`, no new axioms, and warnings as
  errors, and `lake test` passes.
- `doc/a-reduction-conjectures.md` records the result under §1 binder laws,
  next to C1.3, as a positive counterpart to the strictness witness.
- `doc/modules.md` lists the new module if one is added.
