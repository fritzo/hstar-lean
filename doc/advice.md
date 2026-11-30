# Advisor notes

Independent assessments of the proof effort. Each section records the date
and commit at which it was written; later sections supersede earlier ones.

The entries below are historical reviews. A definability and the raw algebraic
cast closure proofs are now complete; consult the [active plan](proof-plan.md)
for current obligations.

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
   - `Head/Exposure.lean` gives one level of head information and is the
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
   on `Head/Exposure.lean`. This is needed for SEMI raise and for A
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

## 2026-10-29, commit 8252292

Reviewed at `8252292c8a26a91b8296c75560282bb722bcd5fb`
("Prepare review checkpoint after Bohm approximation proof").

These are observations and possible directions, not instructions. The
author knows the development best and should weigh them against their own
judgment and intuition.

### Summary

This is substantial progress, and the documentation remains admirably clear
about what is proved. Observational Böhm approximation is the headline
result. With it, A completeness now reduces to covering the observations of
admissible pairs of finite normal terms. The union completion is a good
correction of the previous advice, which suggested a plain ideal completion;
the `Nat ∪ {∞}` example shows why that would not have preserved the needed
suprema. SEMI repair and the greatest-partner theorems for every seed are
also real advances.

Neither main theorem is proved yet. The remaining A obligation is the
decomposition of an arbitrary admissible finite normal pair, and SEMI raise
is still open. Most generator-independent obstacles now appear to be
cleared, so this may be a natural moment to shift more time toward the
central question.

### Things that may be worth considering

1. **A written case analysis may now pay off.** With approximation proved,
   one possible next step is a paper induction on the finite normal
   retraction `r₀`, with the section s arbitrary. The natural cases seem to be
   `r₀ = ⊥`, a join `r₁ ⊔ r₂`, and a head form `λq y₁…yₙ. q M₁…Mₘ`. Even a partial
   write-up, with each case marked as proved, checked by search, or
   conjectural, could show either a proof outline or a missing generator.
   Inducting on the section instead, or on the pair's interaction, may
   turn out more natural; the author may see a better organization.

2. **Join-preserving generators might not suffice.** The continuation pair
   shows that literal generation fails; the docs rightly note that this does
   not yet refute coverage by the supremum. A related pair may be worth
   examining:

   ```text
   R  q   = q I
   S' x k = semiCandidate k x
   ```

   It appears admissible from results already proved: `semiCandidate` fixes
   I, so `R (S' x) = x`. Since `semiCandidate` is extensive, it also
   dominates the continuation pair. Adding only the continuation seed does
   not obviously cover it, since at `k = K` the section can reach TOP.

   More generally, the greatest partner of an evaluation retraction
   `λq. q M` seems to need a test of whether its argument is below M.
   For M = I that test is SEMI. If this intuition is right, a complete
   construction might define A together with such tests, rather than treat
   SEMI only as a diagnostic. This is a conjecture: hand attempts at a
   separating observation were defeated by `(push,pull)` compositions, so
   the certified search may be a better judge.

3. **Adding the continuation seed looks cheap and sound.** `(C I I, C I)` is
   exact, and extra sound generators cannot hurt definability. A rough
   sketch suggests that it, together with the existing pre- and
   post-operations, also generates the projection/injection pair. One cost
   to consider is that it breaks the join-preservation invariant used by
   `Semi/Join.lean`. That might be avoided by keeping SEMI on the old family.

4. **The join case may deserve particular attention.** A Church pair does
   not distribute over joins in its components, because a test function can
   use r twice and take different branches each time. A supremum of pairs,
   by contrast, commits to one pair per observation. So covering
   `⟨r₁ ⊔ r₂, s⟩` seems to need a generated retraction dominating both
   branches. It is not clear that any current operation produces this. It
   may be resolved by something not yet noticed here, but it seems a likely
   place for the decomposition to succeed or to reveal a missing operation.

5. **Some remaining obligations could perhaps wait.** Extending application
   to the completion and identifying it with D∞ do not seem to be needed to
   state or prove `Completion.ADefinable`. They could reasonably be deferred
   if time is better spent on the core question.

### Balancing exploration

Searching for new generators is a natural direction, but it may be wise to
reserve some time for other approaches, in case the generate-and-close
design is not the right shape for the answer. Some possibilities:

- **Direct proofs of A that bypass SEMI.** A might be defined directly by a
  fixed-point equation on pairs, without first building SEMI. One example
  is a recursion along the Böhm-tree structure of the retraction, pairing
  each retraction with an approximation of its greatest partner. If A is
  definable, SEMI might then be derived from it rather than the reverse.
- **Alternative proof strategies for completeness.** Instead of decomposing
  pairs syntactically, one could argue semantically. Possibilities include
  a game or probe characterization of the observations of A, a
  topological argument using DIV as a two-valued observation space, or a
  logical relation on types. Any of these might avoid enumerating repair
  moves.
- **Possible disproofs.** It may be worth spending a little time asking
  whether A could fail to be definable. Definability of A would make
  `{C | C[A] converges}` recursively enumerable, while the obvious
  description uses a Π⁰₂ admissibility condition. A reduction from a
  non-r.e. problem to convergence of A in some context would settle the
  question negatively. Even an unsuccessful attempt might show what a
  positive proof must exploit.
- **Studying A in a concrete model.** Computing finite parts of A's Böhm
  tree in Scott's model, or by search over small admissible pairs, could
  suggest its shape directly. That might make a candidate definition easier
  to see than inferring one from generator closure.
- **Restricted or weaker theorems.** Definability of A restricted to some
  fragment, such as pairs of bounded Böhm depth or join-free retractions,
  could be a useful stepping stone. It would show which ingredients the
  full proof needs.
- **Fritz's intuition.** The proof plan anticipated seeking Fritz's
  intuition on completeness early. Now may be a good time, since the
  foundational machinery is in place and the open questions are crisp.

None of these needs to displace the current work. A modest share of time on
one or two of them might reduce the risk of committing too long to a single
strategy.

## 2026-10-29, commit 3e100c1

Reviewed at `3e100c1591b3e1b31ad2e9233f644d9fe10489e5`
("Correct note in ideas.md"), shortly after the SEMI milestone `b6733c1`.

These are perspectives and ideas, offered for the author to weigh against
their own judgment. The author is closest to the mathematics and should feel
free to set any of them aside.

### Summary

Congratulations on SEMI. It is a genuinely hard separation argument, and
it was carried through cleanly. `semi_definable`, `div_definable`, and
`ADefinable_of_generated_complete` depend only on `propext`,
`Classical.choice`, and `Quot.sound`, as the checkpoint states. The
quantifier order in the extraction (one exact generated assignment chosen
before quantifying over environments) looks like a reusable idea, not just
a SEMI-specific trick.

A completeness is where it was at the previous review: reduced cleanly to
finite normal pairs, with the bottom case and several local cases solved,
and the join and nonlinear head cases open. This is not a criticism; the
foundational work had to come first. It does suggest that the project may
now be at a good point to aim its strongest tools at the central question.

### Some observations

1. **The wide continuation section preserves joins.** This may change how
   much weight the generator counterexample carries. Since
   `semiCandidate_range` puts `semiCandidate f` in {BOT, I, TOP}, the map
   `x ↦ semiCandidate f x` preserves binary joins for each f. Hence, by
   extensionality,

   ```text
   T x f = x ⊔ semiCandidate f x        (wideSemiContinuation)
   T (x ⊔ y) = T x ⊔ T y.
   ```

   `E_I` also preserves joins. So the pair `(E_I, T)`, which is admissible
   and dominates every admissible pair with retraction `E_I` (including
   the continuation pair), is not excluded by the join-preservation
   invariant. This has been checked only by hand from existing theorems.

   One question that seems informative and small is whether
   `⟨E_I, T⟩ ≤ generatedPairs`. A positive answer would cover a whole
   retraction class at once. A negative answer would suggest `(E_I, T)` as
   a seed. Unlike `(E_I, C)`, it would keep the `Semi/Join.lean` invariant,
   which removes the cost noted in the previous review. It would also be a
   modest step toward defining A together with SEMI-like guards, if that
   direction ever appeals.

2. **SEMI's extraction might have a dual for A.** SEMI turns a *failed*
   comparison into one generated witness. A completeness asks for the
   dual: turning a *successful* observation `C[⟨r₀,s₀⟩]` of an admissible
   finite normal pair into a generated pair (or finite join) that also
   passes C. The dual is harder, since generated pairs must now act as
   witnesses rather than probes. Still, the replay and readback machinery
   (`FiniteDemand`, `BoundedHead`, `NormalReadback`, `ObservationContinuity`)
   seems well suited to it.

   One option, much like stating `BohmHeadCover` before proving it, would
   be to state this reconstruction as a Lean proposition and attempt cases
   in increasing difficulty: linear head forms, then joins, then nonlinear
   heads. A failed case would point to exactly what a new generator would
   need to do, as `pair-decomposition.md` already anticipates.

3. **Local moves may be reaching diminishing returns.** The continuation
   closure, saturation, and quoted-pair results are correct and carefully
   scoped. Without a reconstruction attempt to drive them, though, it is
   hard to know when enough sound moves have been added. The author's own
   note that "further enlargements should be driven by a failed
   reconstruction case" seems exactly right.

4. **A computability lens may help both directions.** This is a hunch,
   not a checked argument. By downward closure, C passes A iff some finite
   demand pattern of C is admissible. Admissibility of finite normal pairs
   seems only co-r.e., since compositions of finite normal terms are
   Turing-complete. So A's observation set looks Σ⁰₂ a priori, whereas
   definability needs Σ⁰₁. A proof would then have to show that the
   Π⁰₁ content of admissibility can always be lowered to BOT within a
   single observation. In the hand examples I tried, it could be.

   - **A possible stress family.** The self-application retraction
     `d q = q q` with sections `K P`, where `P P = BOT` is undecidable,
     might be a natural place to look for either a positive pattern or the
     start of a disproof. The repository already identifies d as
     pathological (`selfApply_sections_no_upper`).
   - **Why the naive Scott-model argument fails.** It goes: compact
     admissible pairs are decidable, so A is r.e., so A is definable. It
     breaks because compacts such as the "equals TOP" test are not
     SKJ-definable. Writing this down might clarify what a proof must
     exploit.

5. **Deferrals still look reasonable.** Extending application to the
   completion and identifying it with D∞ are not needed to state or prove
   `Completion.ADefinable`.

6. **A small documentation idea.** `README.md` and `proof-plan.md` are now
   long running logs. A short "current frontier" note, such as the open
   statement, the solved cases, and the next attempted case, might make
   Fritz's reviews quicker. This is entirely optional.

### Closing thought

The infrastructure is strong, and the SEMI proof shows that hard structural
arguments are within reach. If there is one thing worth considering, it is
spending some time on a single direct attempt at observation reconstruction
for A. Whether it succeeds or fails, it would likely say more about the
generator design than further local constructions. How to balance this
against other directions is the author's call.

## 2026-10-30, commit 06334f8

Reviewed at `06334f837d71add18d2fe11aeee76ae50c85d0f7`
("Compute normal representatives after arbitrary finite eta cuts"),
with `Cut/Program.lean` and `Cut/Decoration.lean` in progress.

These are gentle suggestions, offered for the author to weigh against
their own judgment. The author is closest to the mathematics, and any of
them may reasonably be set aside.

### Summary

The pace and care here are impressive. Since SEMI, the direct
reconstruction attempt suggested last time has been carried out: the
callback induction reduces to one named premise, and a second, independent
route via eta masks has appeared. The documentation remains scrupulous
about what is proved. A is still open on both routes.

My overall impression, offered tentatively, is that the eta-mask route may
now be the more promising of the two, because it addresses the
computability gap directly. The callback route's remaining premise may be
closer to the whole problem than to a leftover case.

### On the callback-reconstruction route

`Archive/PairHeadInduction.lean` is a clean structure. Ordinary computation,
section heads, DIV-visible cases, cancellation contexts, and joined section
outputs are all discharged, leaving `ResidualRetractionStep`.

A few observations about that premise:

1. **It is defined by exclusion.** It covers a retraction applied to an
   argument that is BOT at DIV/BOT and is neither a cancellation context
   nor a joined section. That seems to be exactly the balanced,
   self-referential use of the pair. It may also be where the Σ⁰₂ versus
   Σ⁰₁ gap noted in the previous entry must be faced. Each discharged case
   has a syntactic shape that supplies its witness; the residual has none.
2. **The repository's own boundaries point the same way.**
   `Counterexamples/BalancedCallback.lean` shows that post lifting alone is insufficient,
   and `ArityAdjoints.lean` shows that conjugation completeness alone does
   not finish A. A general extraction procedure probably needs to be
   designed, rather than assembled from the existing rules.
3. **Some recent class theorems are not yet connected to the premise.**
   As far as I can tell from imports, `IterationJoin`, `SquaringJoin`,
   `CoordinateJoins`, `ExchangeJoin`, and `TypedCallbacks` are leaves:
   no other module imports them, and `ArityJoin` reaches only
   `AritySections`. None feeds `PairHeadInduction`. These results are
   correct and carefully scoped, but they may not shrink
   `ResidualRetractionStep`.

If this route continues, one possibility is to pause class-by-class
coverage and write a paper sketch of a general witness extraction for
balanced payloads. The `BalancedCallback` example
`r (λx. s x x) K I BOT` might be a good first test of any such sketch.

### On the eta-mask route

This route seems to reduce A to one crisp question. Density is proved:
masked admissible pairs have supremum exactly A, uniformly over base width.
If admissibility of masked finite normal pairs were decidable, or merely
certifiable by finite normalization, A would be the join of an r.e. family
of finite admissible pairs. That join is definable by a standard, if
laborious, enumerator and self-interpreter. The generator set would then
no longer matter.

The depth-one and depth-two theorems are encouraging. Both give total,
exact Boolean tests with no admissibility premise, and the width bound
defeats the depth-two counterexample.

One possible risk, offered as a hunch: the masks are not finite types. The
base `q₀ f = K (f BOT)` passes an arbitrary untyped value through, which
can then interact unmasked with the other component. That is what the
depth-two example exploits, and the wider base repairs it by making the
leaked value rigid. At deeper layers, rigid values from one layer become
arguments to further source computation, and the docs already note that
raising rank can enlarge previously erased arguments. A general induction
may therefore need a termination measure that survives this enlargement.
`EtaCutNormal` and the new cut programs transport a completed
normalization through refinement, which is useful, but they do not yet
address a composite that diverges before masking.

Some possibilities that might help:

- **A paper argument first.** It may pay to find an explicit termination
  measure for arbitrary depth on paper before further Lean scaffolding.
  The plan's own caution against building the interpreter early might
  extend to the cut-program machinery as well.
- **Computational tests of candidate measures.** The search executable
  could test normalization at depths three and four on random small
  finite normal pairs. The depth-two counterexample came from exactly
  this kind of experiment.
- **A deliberate disproof attempt.** Trying to encode halting into a masked
  composite of two finite normal trees at fixed depth, with width allowed
  to depend on the pair, seems informative either way. Success would
  refute this route and might suggest a disproof of A. Failure might
  reveal the measure a proof needs.

### Process

- The plan's rule to reassess after a commit's worth of work without a new
  mathematical constraint seems wise. Some of the recent join-class
  commits might fall under it for the callback route.
- It might help to tie each new theorem explicitly to one of the two open
  premises, so that side results are easy to tell apart from progress on
  the critical path.
- `README.md` and `proof-plan.md` are thorough but long. A one-paragraph
  statement of each route's single open theorem near the top might make
  reviews quicker. This is entirely optional.
- The deferrals of the Scott/D∞ comparison and application on completed
  elements still look reasonable.

### Closing thought

The project now has two clearly stated gaps, which is itself real
progress. If one thing is worth considering, it is spending the next block
of work on the arbitrary-depth mask normalization question, on paper and
by experiment, since either outcome would say a great deal about whether A
is definable. How to balance the two routes is, of course, the author's
call.

## 2026-11-11, commit 949690d

Reviewed at `949690da3da93f54a144b8d7989d1dd3a4f8263e`
("Characterize finite ABIND forwarding defects by a fresh pair test"),
with `GenericABindDominance`, `GenericABindDischarge`,
`GenericABindForwarding`, and `GenericABindHorn` in progress. The review
covers `a-reduction.md`, `a-reduction-conjectures.md`, and
`generic-abind-audit.md`. I read the Lean statements but did not build them.

These are light suggestions for the author to weigh. Several are hunches,
and any of them may reasonably be set aside.

### Summary

The generic-pair programme has moved quickly. G4 holds for the structural
machine with one exact pair per derivation, and the generic-to-concrete
half of G5 (`closed_adequacy_sound`) already covers every closed SKJA
program, including nested and higher-order uses of A. As I read it, G5 now
needs only the concrete-to-generic direction. The current Lean form of
that direction is `extendedDominance` together with an atom-free context
lemma in `closed_adequacy_of_extended_comparisons`. The single-binder core
is `BalancedRetractionStep`.

### On `BalancedRetractionStep`

The case split in `lift_of_balanced_retraction` is clean. Literal
cancellation, mismatch, and finite forwarding defects are all discharged.
What remains is a retraction applied to an input whose every exposure is a
matching section head with no finite defect. That includes η-expanded
sections, sections reached after computation, and joins of these.

Mathematically, this case looks like two separable pieces:

1. **A semantic bound.** If no exposure has a defect, then concretely
   `x′ ⊑ s′ y′` with `y′` the payload with TOP for the bound variables.
   `retraction_balanced_upper` and `retraction_join_trace_bound` would then
   give `r′ x′ ⊑ y′`. This piece is essentially the open converse of G0.4,
   in concrete form under `PairAtoms`. For a rigid target it might follow
   coinductively, since a missing finite defect at every depth is
   Böhm-tree inclusion in an η-expansion of the variable.
2. **A measure.** Passing from `r′ x′ xs′` to `y′ xs′` goes through an
   inequality, not a reduction, so concrete fuel need not decrease. The
   audit already names this as the next obligation.

One possible snag in piece 1 is that forwarding fields may themselves
contain `r`-headed subterms. A proof that fields lie below their variables
might then need dominance for those subterms. So the two pieces may want
one mutual induction, or a single relation proved by one argument, rather
than two lemmas that call each other.

Some ideas for the measure, offered tentatively:

- **Labelled reduction.** The classical proofs that substitution preserves
  unsolvability use Hyland–Wadsworth labelled λ-terms or the approximation
  theorem. Labelled reduction is strongly normalizing, and the measure is
  insensitive to monotone replacement of subterms. Join (nondeterministic)
  variants exist in the de'Liguoro–Piperno setting already cited.
- **Finite approximants of the pair.** Dominance seems to use only
  `r′ ∘ s′ ⊑ I`, not exactness, so finite approximants of an admissible
  pair should keep every inequality the simulation needs. By continuity,
  a concrete success uses only finite approximants. This may combine
  well with labels.
- **Trace size.** `retraction_trace_separation` already turns one output
  trace into one input trace. A measure on traces of the pair rather than
  on fuel might decrease at the balanced step. I am least sure of this one.

It might also be worth checking whether `Dominance` could be stated for
completed elements. Then `r′` could be replaced by the greatest left
inverse of `s′`, which matches the generic `r` by definition, and the
balanced step would only need to reason about the section. This is only
worth doing if completed elements are cheap to use here.

### A possible route to full G5 without the context lemma

G0.2 is refuted in a live pair, and the atom-free context lemma is still
open. An alternative may avoid it. The argument would go as follows:

1. If `M[A := Afp]` converges, compactness of convergence and
   `A_eq_sSup_adaptivePairs` give a finite join `J` of pair callbacks
   `λf. f rᵢ sᵢ` such that `M[A := J]` converges.
2. Prove dominance for **extended terms with a dynamic pair assignment**.
   Each fresh name the generic machine creates is assigned the admissible
   pair chosen by the corresponding concrete join branch. If the concrete
   image converges, the generic term converges.

`BadForward.concrete_semi_top` already evaluates extended terms under an
`atoms` assignment of all live pairs. A multi-name `PairAtoms` would
therefore extend existing machinery rather than add new machinery. If this
works, it subsumes `BalancedRetractionStep` and both mixed comparisons. The
single-binder theorem would then be a waypoint rather than a prerequisite.

The same theorem may also give the hard direction of **G1** for atom-free
contexts. If `C[M]` converges generically, then `observes_concrete` gives
convergence of the compiled program. H* precongruence then gives
convergence with `N` in place of `M`, and extended dominance would bring
that back to the generic `C[N]`.

### On G0.2 and G0.4

The G0.2 counterexample uses exactly the frame `r [·]`. Since `r` is strict
and inspects the head of its argument, the call-by-name evaluation contexts
here look like `E ::= [·] N | r E`. A CIU-style lemma (Mason–Talcott), with
those frames and closed instantiations, might hold where the purely
applicative lemma fails. Howe's method could then give precongruence for
the corresponding simulation. This may not be needed if the route above
works, but it could make the comparisons inside a live pair tractable.

For the converse of `fresh_section_test_iff`, a small piece of E1 aimed at
balanced inputs might be informative before any proof. Candidates include
η-expanded sections, joins of sections with different payloads, and
forwarding fields that contain `r` or another pair's section. These could
be compared against box and field-box pairs. A concrete success with
generic failure there would locate the problem precisely.

### On the other conjectures

- **G2.** Under G5 and G1, G2 is mostly a corollary. A direct contextual
  proof seems worthwhile only if the reducer needs discharge before G5.
  The pure-callback cases in `GenericABindDischarge` may already suffice.
- **G6.** H4 is G3, and the definability obstacle remains. This route
  seems reasonable to keep as background.
- **G7.** The lambda-mismatch refutation suggests a change to Pomagma's rule
  table. It could mark which rules are head-machine steps, valid only in
  beta-first position, and which are claimed as contextual equations.
  That would keep the reducer from applying head rules under lambda.
- **G8.3.** This seems largely answered by `adaptivePairAdmissible`. The
  remaining question, a family without synthesis, may be a nice side
  problem but probably does not affect G5.

### Documentation

- The dependency diagram still shows G4 as open and G0.2 as a plain
  prerequisite. A short status mark on each node (checked, structural,
  refuted, open) might help readers. This is optional.
- If the unconditional half of G5 is mentioned in the summary of
  `a-reduction.md`, readers can see at once that only one direction is
  open.

### Closing thought

The remaining gap for G5 looks smaller and more concrete than G4 did. If
one direction is worth considering, it may be to settle on a measure that
survives monotone replacement, perhaps labelled reduction, before
extending the case analysis further. It might also help to state dominance
for extended terms with dynamic assignments, so that one theorem serves
G3, the mixed comparisons, and G1 together. How to proceed is, of course,
the author's call.
