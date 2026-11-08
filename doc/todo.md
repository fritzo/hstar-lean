# Remaining proof tasks

Unresolved tasks from Pomagma's operational A design. The proved and
refuted tasks, exact theorem names, counterexamples, and review commands
are in [the operational task audit](operational-task-audit.md).
`ABIND r s. M` means `A (λr s. M)`, and `Tσ` is the raw polynomial cast
with erasure `Eσ`.

**T1.3 (generic repaired candidate).** Give an explicit finite syntactic
repair on head normal forms, including arbitrary nonnormal payload
programs, with

```text
Tσ x = candσ x ⊔ SEMI (Eσ x) BOT.
```

**T3.4 (Church closure).** Prove or refute
`Hereditary.TypedOutputCover ChurchNumeral.typeCode`, and then the
corresponding premise for general hereditary codes. Preserve a shared
finite witness through the whole observation context. See
[hereditary-casts.md](hereditary-casts.md).

**T4.1 (mixed composition).** Decide when an arrow code composed with a
polynomial code is a closure, and when μ codes compose to closures.
Seek a structural criterion for the general codes, using the fixed-point
preservation obligation recorded in the task audit, or give counterexamples.

**T4.2 (typing soundness).** Specify a cast-inserting term translation for
System F through V, and prove
`Γ ⊢ a : A ⇒ ⟦A⟧ ⟦a⟧ = ⟦a⟧`, including its environment and substitution
contracts.

**T4.3 (no universal retraction).** Prove or refute nonexistence of a
behavior p satisfying all three conditions:

```text
p p = p
∀ x, p x ∘ p x = p x
∀ x, x ∘ x = x → p x = x.
```

The target is this concrete contextual quotient; a nonexistence result in
a different domain model requires an explicit transfer theorem.

## Search soundness premises

Premises of the lambda-join search design in
`../pomagma-private/doc/nn_sat_design.md` that are not yet proved. Its
lifts, relaxations, probe bounds, witness substitution, and nogood
subsumption need only context monotonicity and beta. Its conjunction claims
are `exists_splits_iff`, `exists_splitsMany_iff`, and
`killed_iff_le_killableUpper` (see [conjunction-splitting.md](conjunction-splitting.md)).
The items below are the remaining semantic premises. Each is stated for
concrete `Behavior`; a theorem about a Lean model of AffineStore syntax is
a correspondence argument for the C++ reducer, not a proof about it.

**S1 (soundness of the local additivity test).** Pomagma's search classifies
a JOIN occurrence as equational by the syntactic test

```text
additive(f) = f is TOP or KON
            | f = ABS(b) and additive_in(b, 0)
            | f = JOIN(parts) and every part is additive
additive_in(t, x): x occurs in at most one child of each APP, along an
                   additive argument or a head, in every JOIN part
```

Prove that `additive f` implies `PreservesJoin f`, and that
`additive_in t x` implies `t[x := a ⊔ b] = t[x := a] ⊔ t[x := b]`. A false
positive yields unsound refutations: probe pruning removes a part only by
the equation `R = ⊔ⱼ R[π := pⱼ]`. `JoinContext` in `Hstar/JoinContexts.lean`
already proves a fragment (`JoinContext.eval_sup`), but its `map` case
accepts only a fixed list of operators. Generalize it by
- `map` over any expression whose value preserves joins, as a premise,
  which covers additive abstractions defined recursively;
- a join of two contexts, both containing the hole (`x` in every part);
- hole-free subterms anywhere, including constant arguments.

Then prove S1 by mutual induction, interpreting the test on a lambda-join
`Expr` with TOP and K.

**S2 (additivity from binding sites).** A reverted pomagma experiment
marked an argument additive under a variable head `u` when every value
bound to `u` preserves joins (digit selectors `λu. u a₁ … aₖ`). It made all
64 hard-Sudoku occurrences equational. Its soundness was argued only
informally. State and prove the lemma it needs: a context whose hole is an
argument of a variable head is additive at every environment that assigns
join-preserving values to that variable. In `JoinContext`, this is `map`
over a variable with the premise `PreservesJoin (env v)`. The difficult
part is the static premise: state which binding sites guarantee that every
instantiation of `v`, including copies and values passed through other
functions, preserves joins, and prove that guarantee for a decidable
syntactic criterion.

**S3 (refutation by closed head regions).** The search graph refutes a set
of explored non-HNF nodes whose head steps lead back into the set, where a
head JOIN leads to all of its parts. It also refutes a node when every part
of its head JOIN is refuted, and treats removal of BOT parts and duplicate
parts as equations. For SKJ code this is close to the definition:
`Converges` is a finite `Succeeds` derivation that chooses one JOIN part at
each `j_left`/`j_right` step. The missing statement is for lambda-join
terms: define nondeterministic head reduction on closed lambda-join `Expr`
and prove that a term converges, after compilation, iff some finite head
path reaches a head normal form. Region soundness and backward propagation
then follow by induction on that path.

**S4 (additivity beyond chains).** Every behavior is additive on a chain:
if `a ≤ b`, then `f (a ⊔ b) = f a ⊔ f b` by monotonicity. The range
`{⊥, I, ⊤}` of SEMI is a chain, and SEMI preserves joins
(`semiCandidate_join`). Hence a copied JOIN wrapped in SEMI is equational.
The converse fails, as checked by hand for

```text
a = λx. x ⊤ ⊥,   b = λx. x ⊥ ⊤
```

These are incomparable, yet `f (a ⊔ b) = f a ⊔ f b` for every `f`. Each
copy of `a ⊔ b` passes only TOP and BOT into the head path, and these
affect convergence only by reaching the head, which ends the path. So a
mixed choice converges only when the uniform choice made at that copy
converges. By contrast, `⟨I, ⊥⟩` and `⟨⊥, I⟩` are not additive under
`g z = z K (z F)`, because I passes control on and lets g conjoin two
copies. Prove the counterexample in Lean, then characterize the pairs on
which every behavior is additive. The conjectured shape is that additivity
fails exactly when a context can conjoin a distinguishing observation of
`a` with one of `b` across two copies, relating this to the
uniform-killability theorem.
