# Ideas from Fritz's old notes

This collects ideas from Fritz's notes `~/notes/ideas/definable_types.text`,
written between 2008 and 2025. Ideas are corrected where necessary and
compared with the current development at commit `d3d9822`. The notes are
informal, and several of their claims are wrong. Nothing here should be cited
as established unless it is marked as proved.

Entries are cited by date and outline address, for example
2015:10:23-26 (N1.Q1.N1). That means: in the entry dated 2015:10:23-26, the
first note, its first question, and that question's first note.

**Orientation warning.** Entries before 2015:09 mostly write pairs in
section-first order `<s,r>`. Entries from 2015:10:23-26 onward use
retraction-first order `<r,s>`, as this repository does. Everything below
uses retraction-first order.

Status labels:

- **Proved**: checked in Lean, with the theorem named.
- **Checked by hand**: a short calculation given here, not yet in Lean.
- **Hunch**: plausible, but not checked.
- **Incorrect**: wrong as written in the notes, with a correction.

## 1. Ideas already reflected in the development

These show that the current route matches Fritz's long-standing intuition.

- **Observation-wise coverage.** 2014:11:13-12:29 (Q1.N1), step 2, and
  2015:09:12-13 (N3), Propositions 1 and 2, reduce completeness to this:
  every successful context of an admissible pair of finite Böhm trees is
  also successful on some enumerated pair. **Proved** as a reduction in
  `Pair/Approximation.lean::admissible_pair_bound_iff_bohm`. The covering
  statement itself remains open.
- **Strong directedness.** 2013:09:02-05 (N1.N2) observes that "each improper
  use of an A-bound type variable requires a different pair to witness
  error". (N1.N2.N1) proposes pairs that "simultaneously witness every
  finite set of improper uses". 2014:09:17-20 (N1.N3.Q1.N1) separates this
  from the weaker directedness of the old `Simple` construction, where
  `p1|p2` suffices. This is the join problem in `pair-decomposition.md`.
  `Pair/JoinObstruction.lean::admissible_pair_sup_counterexample` now
  **proves** a concrete instance.
  - Admissible pairs are not directed. Any upper bound of `(I,I)` and
    `(BOT,TOP)` needs `r ≥ I` and `s ≥ TOP`, hence `r ∘ s ≥ TOP`
    (**checked by hand**). Generated families therefore cannot simply be
    closed under upper bounds.
- **The generator set.** 2015:10:23-26 (N1) proposes essentially the
  current seeds and operations: `(I,I)`, `(BOT,TOP)`, `(DIV,BOT)`, `(C,C)`,
  copy/join, and the pre, post, and compose operations. It uses the
  correct copy/join orientation in (N1.Q1.N1), where `copy ∘ join = I`.
- **A can return a function that does not preserve joins.** 2025:11:11
  (N1.Q1.A1) gives the following example (**checked by hand**):

  ```text
  x = <I,BOT>,  y = <BOT,I>,  g z = (z K) (z F),  f = λr s. g
  A f = g,  g (x ⊔ y) = I,  g x = g y = BOT.
  ```

  This concerns join preservation by the output `A f`, not by A in its
  callback argument. Each Church pair preserves joins of callbacks. The
  current aggregate does too, **proved** in
  `Pair/Aggregate.lean::generatedPairs_preservesJoin`. It returns every
  definable g on the constant callback `λr s.g`, **proved** as
  `generatedPairs_constant`; `generatedPairs_has_nonlinear_output` checks
  that some outputs nevertheless fail to preserve joins.
  The cross-term mechanism is the same as in the continuation
  counterexample. (N1.Q2) suspects that the codes of simple types do give
  join-preserving types. For SEMI this is **proved** as
  `Semi/Join.lean::semiCandidate_join`. A general characterization of which
  codes f make `A f` join-preserving would be a small side result.

## 2. Possible simplifications of the seed set

### The (lower, K) seed is derivable — checked by hand

2015:10:23-26 (N1.Q1.N1) derives it from copy/join and the safety pair:

```text
compose((W, joinArgs), pre(BOT, TOP))
  retraction  W ∘ CB TOP         : x ↦ λy. x (TOP y) y = x TOP = lower x
  section     CB BOT ∘ joinArgs  : x ↦ λy z. x (BOT ⊔ z) = λy. x = K x
```

The two steps use eta and `TOP y = TOP`. Removing `(lower,K)` from
`pairSeeds` would shorten the seed case analyses. Alternatively, a Lean
lemma could show it is generated. The arity checker in
`Head/CheckArity.lean` could then cite the derived pair.

### Only a weakened (push, pull) is derivable — checked by hand

2015:10:23-26 (N1.Q1.N2) derives `(push, pull')`, where
`pull' x y z = x (DIV y ⊔ z)`:

```text
compose((W, joinArgs), pre(DIV, BOT)) = (push, pull').
```

Here `pull' ≤ pull`. If y is bottom, both sides equal `x z`. Otherwise
`pull' x y z = x TOP ≤ TOP = pull x y z`. Since `pull` is the greatest
partner of `push` (**proved**, `AdjointPairs.lean::push_pull_galois`), this
derived pair is genuinely weaker.

(N1.Q1.Q3.A1) defines `pull_n x y z₀…zₙ = x z₀ … (DIV y ⊔ zₙ)`, generated
by C-permutations, and asks in (N1.Q1.Q3.A1.Q1) whether
`<push,pull> = ⨆ₙ <push,pull_n>`. **The answer is no** (checked by hand).
Each `pull_n BOT y` is bottom, but `pull BOT TOP = DIV TOP = TOP`. So the
callback `λr s. s BOT TOP` accepts `(push,pull)` and rejects every
`(push,pull_n)`. Other generated pairs, such as `(BOT,TOP)`, still pass this
particular callback. So `(push,pull)` looks like the one arity seed that is
not derivable. This is a hunch: the calculation only rules out the `pull_n`
family.

### Permutations — checked by hand

2015:10:23-26 (N1.Q1.Q3.A1) observes that n-fold post-conjugation of `(C,C)`
swaps arguments n+1 and n+2. Composition then yields `(π, π⁻¹)` for every
finite permutation π, because adjacent transpositions generate the symmetric
group, and composing them in one order on retractions and the reverse
order on sections gives the inverse. This suggests the restricted theorem
in Section 7.

## 3. More continuation pairs

2015:10:23-26 (N1.Q1.Q3.A2) and (N1.Q1.Q3.A3) give two more retractions for
the continuation section `C = CI = λx k. k x`:

```text
R₀ q = q I                     (the pair in ContinuationPairs.lean)
R₁ q = λx. q (C x)    = CB C q
R₂ q = λx y. q ⟨x,y⟩  = curry q,   and uncurry = C
Rₙ q = λx₁…xₙ. q (λk. k x₁ … xₙ)
```

- **Proved:** `ContinuationClosure.lean::continuationArity_apply` and
  `continuationTuple_apply` give the n-ary formula. Each `(Rₙ, C)` is exact, since
  `Rₙ (C f) = λx₁…xₙ. (λk. k x₁…xₙ) f = f x₁…xₙ = f` by eta.
- **Follows from proved theorems:** no `(Rₙ, C)` is literally generated.
  Every generated section preserves joins
  (`Semi/Join.lean::GeneratedPair.preservesJoin`), and C does not
  (`Search/StressPairs.lean::continuation_not_preservesJoin`).
- **Checked by hand:** `R₁` already occurs in a derived pair. It is the
  retraction of `pre(E_I, C) = (CB C, λf x. f (x I))`. That pair has a
  different section, so it does not settle coverage of `(R₁, C)`.
- **Hunch:** `continuation_lift` produces evaluation retractions `E_s`, while
  `R₁` and `R₂` precompose with a continuation instead. So the `Rₙ` family
  may need its own move, or may be covered observation by observation. They
  are natural next stress pairs, especially against callbacks that use the
  retraction more than once.

**New proved consequence:** `ContinuationClosure.lean` combines every Rₙ
into a single finite retraction `R_all`, with `R_all ∘ C = I` and
`Rₙ ≤ R_all` for all n. It uses the corrected closure V on an operator
preserving this fixed section; it does not assume a greatest retraction.
Thus one Church pair can support different arities at different uses of
its retraction. This pair has not been added to the original generator set.
`continuationArity_join_observation` also gives a finite example where the
joined R₀/R₁ passes `r r BOT TOP` and both separate retractions fail it.
The stored-section rule itself is implemented in `Archive/QuotedPairs.lean` with
admissibility certificates, but not yet a verified SKJ enumeration interpreter.

## 4. Indexing by sections, and the r/s asymmetry

2015:11:03-26 (N1) defines `p(s) = ⨆{r | r ∘ s ⊑ I}`, the greatest
retraction for a section. (N2.Q2) asks "How does r,s symmetry break?" The
current results give a sharp answer:

- **Retractions for a fixed section have a join.** For binary joins,
  `Admissible (r₁ ⊔ r₂) s` holds iff both are admissible. This is
  **proved** as `Pair/Approximation.lean::admissible_sup_left`. For
  arbitrary joins, `p(s)` should be admissible in a completed model by
  distributivity in function position. That is a **hunch** until
  application is extended to the completion.
- **Sections for a fixed retraction need not have one.**
  `Pair/JoinObstruction.lean::selfApply_sections_no_upper` **proves** that
  `d q = q q` has two admissible sections with no common admissible upper
  bound.
- **Greatest retractions can be undefinable.** 2015:11:03-26 (N2.Q6.A1)
  sketches a definable section s, built from a stream encoding the halting
  problem, whose `p(s)` is Π⁰₁ and hence undefinable. **Hunch**: the
  sketch is plausible but has not been checked carefully. Its moral,
  (N2.Q6.Q1.A1.N1), is sound regardless: "A's must enumerate ⟨r,s⟩ pairs
  with r strictly below p(s)."
- **Composition gives partners, not necessarily greatest ones.**
  2015:11:03-26 (N1.Q2) asks whether `p(s ∘ s') = p(s') ∘ p(s)`.
  - The inequality `p(s') ∘ p(s) ⊑ p(s ∘ s')` holds (**checked by
    hand**): `p(s') ∘ p(s) ∘ s ∘ s' ⊑ p(s') ∘ s' ⊑ I`.
  - Fritz doubted equality, and it is unknown. If equality fails,
    decomposing a section into elementary sections yields some partner,
    but not the greatest one.

**A possible reorganization (hunch).** 2015:11:03-26 (N3) and (N3.Q4)
propose induction on the section rather than the retraction:

- Every admissible retraction for a finite normal section s₀ lies below
  the single element `p(s₀)`. So joins in the retraction slot are absorbed
  semantically.
- For example, the join obstruction in `pair-decomposition.md` has
  section BOT. There `p(BOT) = DIV`, by `AdjointPairs.lean::le_div_iff_strict`,
  and `(DIV,BOT)` is a seed.
- What remains is to approximate `p(s₀)` from below by generated
  retractions whose sections dominate s₀, so that each observation is
  covered by one generated pair.

This moves the join difficulty to joins in the section, where it appears as
a meet (next item). It may still be the easier side, since retractions for
a fixed section form a lattice-like family and sections for a fixed
retraction do not.

**Joins in the section (corrected).** The table in (N3.Q4.N1) assigns the
section `J x y` the retraction `Meet{r(x), r(y)}`. The correct statement is
as follows (**checked by hand**):

- Every retraction admissible for `s₁ ⊔ s₂` is admissible for both s₁ and
  s₂, by monotonicity, so `p(s₁ ⊔ s₂) ⊑ p(s₁) ⊓ p(s₂)`.
- A retraction that preserves binary joins and is admissible for both is
  admissible for their join.
- Meets of definable terms need not be definable, so this case needs care.

**Other entries in the table look wrong or orientation-confused.** For
example, the row `CB x` should involve precomposition with a retraction for
x, not `⟨r(x)⟩`. Treat the table as a sketch.

**Incorrect: (N3.Q4.N2.Q1.A1).** It argues that
`⨆{r | s' ≪ s, r ∘ s' ⊑ I} = ⨆{r | r ∘ s ⊑ I}`. A smaller section has more
admissible retractions, so the left side can be strictly larger. The
statement actually needed is observation-wise continuity: an observation
of `(r,s)` succeeds on some finite approximation of both components. That
is now **proved** by `Pair/Approximation.lean::pair_context_bohm_approx`.

**Unverified: (N3.Q4.N4).** The meet algorithm on finite join Böhm trees
distributes meets over joins. Whether the H* order on finite join Böhm
trees is distributive, and whether this computes the semantic meet, is a
**hunch** at best.

## 5. A type-annotation calculus for SEMI raise

This is the most developed old idea relevant to an open obligation. The
open obligation is `x ⋢ I → semiCandidate x = TOP`. Repair, arity checks,
and outward bubbling are already **proved** (`Semi/Repair.lean`,
`Semi/Candidate.lean::semiCandidate_bubble`). Raise is also now the
hypothesis of the **proved** conditional theorem
`ContinuationPairs.lean::evalAt_identity_greatest_section_of_raise`, which
increases its value.

Relevant entries:

- 2015:02:17-03:05 (Q2.N1) recalls the thesis, pages 47–48. Annotate a Böhm
  tree with type variables, refine types by unification, and turn any type
  conflict into a Böhm-out witness built from A moves.
- (Q2.A1.Q4) states the intended theorem in the shape of unification.
  There is an algorithm that, for any term x and type a, either fails with
  a Böhm-out proof that `[a] x = TOP`, or succeeds with a repair. This
  matches the repair-or-raise structure of SEMI.
- (N1.N3) lists the rules: expand-bot, expand-top, expand-join,
  expand-lambda, eta-expand, conjugate (`a := b → c`), identity
  (`a' (a x) ⊒ x`), the three clash rules (raising to TOP), bubble-app, and
  bubble-lambda.
- (N1.E1)–(N1.E9) work examples by hand. For instance, `λf x. f x`
  succeeds, while `λx. x x` and `λx y. x` fail, so those are raised.
- (N1.N2) gives the witness rules used by the clash steps:
  `I oo I`, `<TOP> oo K`, `<BOT> oo K|(K div)`, composition, and
  conjugation.

Reading notes:

- In the notes `=]` means `⊒`. The rules derive lower bounds for the join
  over all instantiations of the type variables by A pairs.
- "Conjugate a = b → c" instantiates a variable by a conjugated pair. That
  is sound because the generated family is closed under pre- and
  post-conjugation and composition.
- (N1.N3.Q1) notes that restricting to closed Böhm trees avoids a cut rule.
  `Bohm/Cover.lean` now supplies the finite trees this needs.

Status and caveats:

- The old Coq file `~/github/fritzo/hstar/src/Annotate.v` is only a
  skeleton. `A` is `Admitted`, and `raises_complete` and
  `check_step_checks` use `admit`. There is no proof to port, only a design.
- (Q2.N1.Q1.A1.Q1) asks whether type refinement terminates, or cycles on
  terms like `λx. x x`. That is open and is the first thing to settle.
- **Hunch:** the clash-to-witness map is the canonical separation argument
  that the proof plan calls for. Each witness must be realized by the
  repository's conjugation aggregate, not just by the thesis's `Simple`
  construction.

## 6. Disproof directions

- 2014:11:13-12:29 (Q1.Q1) asks whether definable A would solve the halting
  problem, taking `r = eval` and sections that quote values. (Q1.Q1.A1)
  answers no, because such sections are "inaccessible except by asking for
  `{s | <r,s> [= A}`". A disproof attempt should start by defeating or
  respecting that objection.
- Together with the undefinable greatest partner in Section 4, this
  suggests where a disproof would have to look. It would need admissible
  pairs whose observations can only be covered by partners encoding a
  non-r.e. set, despite the moral of (N2.Q6.Q1.A1.N1). **Hunch:** a
  section with a finite Böhm tree is unlikely to work, so a disproof would
  use an infinite one.

## 7. Restricted theorems as stepping stones

- **Permutations.** 2015:10:23-26 (N1.Q1.Q2.Q3) asks whether `(C,C)` with
  composition and the pre and post operations is complete for permutation
  pairs of lambda-I terms. One direction, generating every finite
  permutation pair, is **checked by hand** in Section 2. Completeness for
  all admissible lambda-I pairs is open.
- **Join-free sections.** (N1.Q1.Q2.Q3.Q2) asks whether A equals the join
  over admissible pairs whose section is join-free (`s ∈ SK`). This is
  open. It is nontrivial, since the seeds `(W, joinArgs)` and `(push, pull)`
  use J in their sections. A yes answer would remove joins in the section
  from the decomposition problem. A no answer would show those sections are
  essential.

## 8. Experiments and alternative statements

- **An old machine-found failure.** 2015:08:03 (Q1.N1), item 2, records
  that Pomagma found the explicit definition with `HOLE = BOT` inconsistent
  with the implicit axioms for A. (Q1.A4) proposes extracting the witness,
  but no witness is recorded.
  - The seed set then lacked `(BOT,TOP)`, `(C,C)`, and copy/join, so this
    does not bear directly on the current family.
  - Rerunning the check with the current seeds, if Pomagma still runs,
    would give an independent way to falsify them. The current Pomagma
    theory is in `../pomagma-private/pomagma/theory/a.theory`.
- **Pairs found by the 2015 search** (2015:08:03-22, N1) are covered
  (**checked by hand**):
  - The retraction Y with section K: `Y q = q (Y q) ⊑ q TOP = lower q`.
    So it lies below `(lower,K)`, whose retraction is greatest
    (`AdjointPairs.lean::lower_raise_galois`).
  - `(CB C, CB C)` is `pre(C,C)`.
- **A generic-pair formulation.** 2015:03:15-25 (N2) characterizes A with
  fresh constants SECTION and RETRACT satisfying only
  `RETRACT ∘ SECTION ⊑ I`:
  `f RETRACT SECTION ⊑ A f` and `(f RETRACT SECTION ⊑ x) → A f ⊑ x`.
  - (N2.Q2) and (N2.Q3) note real soundness conditions: no contrapositive
    use, and the constants must not occur in f or x.
  - The fixed-point variants in (N2) are marked wrong by the notes
    themselves.
  - In Lean, the universally quantified completeness statement already
    plays this role.
- **A minimal axiomatization.** 2025:03:31 (Q1.A1) and (Q1.A2) propose
  three rules:
  - `A ⊑ <TOP,TOP>`;
  - `A B = I`, meaning the join of all `r ∘ s` equals I;
  - `r ∘ s ⊑ I → <r,s> ⊑ A`.

  These three rules are sound; hstar-z3's `simple_theory` uses them, with
  the third as an equivalence. (Q1.A1) also proposes a greatest-element
  rule, `a B = I, a ⊑ <TOP,TOP> ⊢ a ⊑ A`. **Incorrect** (checked by hand):
  `a ⊑ <TOP,TOP>` does not force a to be a join of Church pairs. Take

  ```text
  a = <I,I> ⊔ λf. f (f BOT TOP) BOT
  f = λr s. r BOT ⊔ K <s>          where <s> = λk. k s.
  ```

  Then `a ⊑ <TOP,TOP>`, and `a B = I ⊔ (BOT ∘ TOP) ∘ BOT = I`. Every
  admissible retraction is strict (**proved**,
  `Semi/Candidate.lean::admissible_strict`), so `A f = K <TOP>` and
  `A f I BOT = BOT`. But `a f ⊒ f (K <TOP>) BOT ⊒ <TOP>`, so
  `a f I BOT = TOP`. Hence a is not below A. The inner call of f feeds a
  nonstrict result back in as a retraction, which no admissible pair can
  do.

## 9. Not carried over

Much of the notes concerns SKRJ (random choice), Pomagma engineering,
Huet's regular Böhm trees, and applications. These are out of scope here.
One SKRJ remark is worth keeping in mind. 2014:09:17-20 (N1.N1) and
2014:09:28-10:12 (N1) explain that join-only Böhm trees are easier because
"the join over pairs in A commutes with the Böhm-tree join". With random
choice, a single pair must raise every branch at once. That is the same
strong-directedness issue as in Section 1, and it is already present for
plain joins once a callback uses a pair more than once.
