# Advisor notes

Independent assessments of the proof effort. Each section records the date
and commit at which it was written; later sections supersede earlier ones.

## 2026-10-29, commit 8027762

Reviewed at `8027762a0582fdd18b9aea55312a41264df56432`
("Prove uniform head bounds and SEMI join preservation; prepare review
checkpoint").

### Summary

The infrastructure is solid and honestly documented, but neither main
theorem is proved. Everything so far is the semantic foundation, the DIV
waypoint, and the soundness half of A in the observational quotient. That
soundness result still has to be transported to the completed model, where
the target lives. Soundness was expected to be routine:
each generator visibly preserves `r ∘ s ⊑ I`. The completeness half,
`r ∘ s ⊑ I → ⟨r,s⟩ ≤ generatedPairs`, is the entire research problem.
Nothing has been proved toward it yet, and there is no mathematical argument
for it yet. Testing the generated family for completeness, on paper and by
computer search, should run alongside the remaining generator-independent
Lean work; see "Work tracks".

### What is established

- **The concrete observation semantics.** It covers head success with
  angelic J and convergence under finitely many TOP arguments. Proved: the
  context lemma, genericity, extensionality, and a nontrivial bounded
  join-semilattice quotient instantiating `OrderedAlgebra`. This is a
  reasonable H* on the definable fragment. It is not the right place to
  state the target, however; see "The target lives in the completed model"
  below.
- **Operational leastness and the corrected closure V.** Both are proved by
  induction on the length of an observation. DIV is fully done.
- **The candidate audit.** It caught the Z3 copy/join orientation bug. The
  correct pair is `(W, joinArgs)`.
- **Soundness of the A candidate, in the quotient.** `generatedPairs_isLUB`
  and `generatedPairs_le_admissible_bound` are proved. They compare the
  candidate only with definable upper bounds, so they still have to be
  transported to the completion.
- **No placeholders.** There are no `sorry`s or added calculus axioms.

### Main risks and recommendations

1. **Test completeness of the generated family before formalizing it.**
   It has never been checked whether the seeds
   `(I,I), (⊥,⊤), (DIV,⊥), (W,joinArgs), (C,C), (lower,K), (push,pull)`,
   closed under `B` post-composition, `CB` pre-composition and pair
   composition, are rich enough. Two cheap techniques help.

   - **Invariant hunting.** Find a property shared by all seeds and
     preserved by all generators, but violated by some admissible pair; that
     refutes completeness. As a quick trial, the invariant "a non-strict
     section forces the retraction to be ⊥" fails only because
     `pull ⊥ = DIV`. Composing `(push,pull)` with its pre-composition yields
     the retraction `q ↦ q DIV` with section `x ↦ λz. x ⊔ DIV (z ⊥)`. The
     family is richer than it looks, so hand analysis is unreliable.
   - **Concrete stress tests.** Use admissible pairs whose retraction
     passes its argument a genuine function rather than ⊤ or ⊥:
     - type raising: `(λq. q I, λx k. k x)`;
     - projection/injection: `(λp. p K, λx f. f x ⊥)`;
     - streams: `(head, repeat)`.

     For example, the context
     `a ↦ a (λr s. r (λi. s K (λy. y ⊤) ⊥ (i ⊤)))` converges on the
     type-raising pair but not on the DIV variant above. Whether every
     generated pair fails on it is unresolved.

   Build a small search in Lean, within this repository. It should
   enumerate generated pairs to bounded depth and test them against small
   contexts on which a stress-test pair converges.
   - **Evaluator.** `Succeeds` is an inductive `Prop`, so the search needs a
     fuel-bounded executable head evaluator over `Code`. Prove the evaluator
     sound against `Succeeds`, so that any success it reports is a real
     observation.
   - **Separation from proofs.** Keep the search in its own module or
     `lean_exe` target, apart from the proof library, as the proof plan
     already asks. A counterexample it finds can then be promoted to a
     checked theorem.
   If a counterexample appears, add a sound generator. A likely shape is one
   that supplies a non-trivial function argument such as `I`, not only ⊤ or
   ⊥.

2. **The completeness proof must have a semi-decision shape.** If A is
   definable, then `{C | C[A] converges}` is recursively enumerable. A priori
   it is "some admissible pair passes C", and admissibility is a Π⁰₂
   condition. So the proof must turn each finite observation of an
   admissible pair into a generated pair, which is admissible by
   construction. Admissibility of the original pair cannot serve as the
   certificate. The same reasoning rules out defining A by filtering an
   enumeration of all pairs through a SEMI-style guard. Guards are monotone
   and detect only "too big", while admissibility says "not too big". This
   supports the current generate-only design.

3. **Make observational Böhm approximation the critical path.** The key
   reduction lemma is: every term is the supremum of its finite normal
   approximants, where those approximants may contain joins. In observational
   form: if `C[t]` converges, then `C[a]` converges for some finite
   approximant `a ⊑ t`. Since approximants of an admissible pair are
   admissible, this reduces A completeness to a crisp statement:

   ```text
   every pair (r₀, s₀) of finite join-normal terms with r₀ ∘ s₀ ⊑ I
   lies below a finite join of generated pairs.
   ```

   That is the statement to test computationally. The SEMI raise theorem
   needs the same approximation result.
   - `Bohm.lean` is fuel-bounded and only proves that its output lies below
     the source, so it does not supply this lemma.
   - `HeadExposure.lean` gives one level of head information and is the
     right kind of step. Iterate it into the full theorem in the style of
     `FixedPointApproximation.lean`, rather than extending the normalizer.

   The guiding intuition for completeness is Böhm-tree repair moves. This
   suggests a proof by induction on the finite Böhm trees of `(r₀, s₀)`.
   Enumerate the local repair moves, and show that each is realized by a
   generated pair or by one of the pair operations. A move that the
   generators cannot realize identifies a missing generator. Writing the
   list of moves down explicitly is the most direct route to a paper proof,
   and each move can be checked by the search in item 1.

   The dissertation's Simple construction is background only. There is no
   known connection between it and A beyond both being constructors for
   simple types. Do not expect it to supply the completeness argument or
   missing generators. A is the preferred target: it is more elegant, it exists in
   Scott's model, and an elegant implicit definition of a simple type
   constructor is the goal of the project.

4. **SEMI is only half tractable.**
   - **Repair** (`x ≠ ⊥ → I ≤ S x`): the argument in
     `review-checkpoint.md` built on `converges_head_bound` looks credible
     and near-term. It is reasonable to formalize it next.
   - **Raise** (`x ⋢ I → S x = ⊤`): this is about as hard as A completeness,
     because it requires the generated family to catch every deviation from
     I. Treat SEMI as a diagnostic of the family's richness, not as an
     easier stepping stone to A. If raise fails for `semiCandidate`, the A
     candidate is probably incomplete too.

5. **Process.**
   - **Plan §1 was skipped.** Its exit criterion required a credible
     completeness argument before building a large library. Recent work
     (the sound-only normalizer, SEMI join preservation) adds machinery
     around the open question rather than evidence on it. Prefer work that
     can falsify or confirm the completeness conjecture.
   - **Keep the documentation discipline.** The current docs separate proved
     from conjectural results well.

### The target lives in the completed model

The definable terms are dense in the model but not closed under suprema.
"Least upper bound among definable terms" is therefore not the target. The supremum A exists in the completed model, such as Scott's
model, and the Hauptfrage is whether that supremum is definable.

Consequences for the formal development:

- **The quotient-level theorems are too weak as stated.**
  `generatedPairs_isLUB` and `generatedPairs_le_admissible_bound` compare
  the candidate only with definable upper bounds. If the candidate t is
  below every definable upper bound, it does not follow that t ≤ A in the
  completion, because A need not be approximable from above by definable
  terms.
- **The soundness argument itself transfers.** In the completion, it
  suffices to show that t is the supremum of its finite unfoldings, which
  are finite joins of generated pairs, each admissible and hence below A.
  `FixedPointApproximation.lean` proves this observationally. It becomes a
  statement about the completion once the completion's order is shown to be
  the observational order on definable elements, as it is for the ideal
  completion of the observational quotient.
- **Completeness is unaffected.** `⟨r,s⟩ ≤ t` for definable admissible
  pairs is a statement about definable elements. Since the embedding
  preserves and reflects order, the quotient-level proof suffices.
- **Action.** Choose a completion and restate the target there as
  `⟦t⟧ = ⨆ {⟨r,s⟩ | r ∘ s ⊑ I}`. The cheapest choice is the ideal completion
  of the observational quotient. Prove that the embedding preserves and
  reflects order and preserves the supremum of fixed-point unfoldings. Then
  transport soundness. Update `README.md` and `GeneratedPairs.lean`'s
  docstrings, which currently describe the quotient-level statement as the
  target's soundness half.

### Work tracks

The following tracks are independent and can proceed in parallel. None of
them waits on external review. Completeness tracks 1 and 2 inform each
other, but neither blocks the other.

1. **Completeness evidence.** Write the counterexample search for the
   finite-pair completeness statement. If it finds a counterexample, add a
   sound generator and rerun it.
2. **Completeness argument.** List the Böhm-tree repair moves, check each
   against the generators, and write a paper argument for completeness.
   Record it in `doc/` with every step marked as proved, checked by search,
   or conjectural, so that it can be audited later without blocking
   progress now.
3. **Böhm approximation.** Prove observational Böhm approximation, building
   on `HeadExposure.lean`. This is needed for SEMI raise and for A
   completeness, whatever the final generator set.
4. **SEMI repair.** Formalize the repair argument now. Raise waits on
   tracks 2 and 3, and A completeness shares its separation argument.
5. **Completed model.** Restate the target in a completed model and
   transport soundness to it, as described in "The target lives in the
   completed model". This work is mostly routine, but it changes the
   theorem statement, so do it early rather than at the end.

The only true dependency is that formal A completeness needs tracks 2 and
3. If the search refutes the current family, only track 2 and the
generator definitions need revisiting. Tracks 3 to 5 do not depend on the
choice of generators.
