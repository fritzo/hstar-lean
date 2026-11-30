# The finite callback reconstruction frontier

Completeness of the original generated candidate remains open. A itself
was proved definable by checked enumeration at `f88067c`; see the
[A review guide](a-review.md). This separate direct approach normalizes the
callback rather than decomposing the source components independently.

## Equivalent successful-observation statement

For `b : Bohm 2`, let `b[r,s]` assign its variable 1 to r and variable 0 to s.
The following is equivalent to completeness of the original finite candidate:

```text
for every finite b and admissible r,s,
  b[r,s] ≠ BOT implies
  there is one original generated pair p with b[p.r,p.s] ≠ BOT.
```

This is `normal_callback_may_iff` in `CallbackObservations.lean`. Only
nonbottom observations are needed. Every context of a Church pair has a
closed binary callback representative, and Böhm approximation of that
callback retains its successful observation. The generated witness then
passes the same context. This proves the full order bound on Church pairs,
including contexts that duplicate them.

The stronger invariant `ExactMayCovered` also requires `p.r ∘ p.s = I`.
`ExactDensity.lean` proves that every observation of an original generated
pair has an exact generated witness. BOT/TOP is approximated by a finite
callback induction; DIV/BOT uses the arity theorem below. Density then
passes through post, pre, and composition. Consequently exact reconstruction
for all callbacks is **equivalent** to ordinary original completeness
(`exact_callbacks_iff_normal_may`). It suffices for `Completion.ADefinable`
with the original finite term, but remains open for arbitrary callbacks.

## Checked reconstruction rules

- Every callback with a simple typing under `S : β → α`, `R : α → β`
  has the fixed exact generated witness `(push,pull)`, at any result type.
  `TypedCallbacks.lean` proves this for arbitrary finite lambda-kappa terms,
  so nested binders, joins, and higher-order bound variables are included.
  Its logical relation permits source BOT and target TOP at the abstract
  atom; otherwise it relates a source below `s x` to a target above
  `pull x`. Admissibility relates r to push, and the relation preserves
  nonbottom observations. This does not supply a typing for every callback.
- Constants and joins have exact successful witnesses. A successful join
  chooses a branch; both fields of its witness are retained together.
- Root lambdas are eliminated by substituting TOP for the fresh variable.
  Nonbottom solvability is preserved by application to TOP. Normal TOP
  substitution does not increase tree weight. Kappas drop their unused
  binder in the same way.
- A section head has an exact witness for any finite number of arguments,
  even when those arguments use either field. Post-lift push/pull beyond
  that arity; its section then returns a nonbottom pull result.
- Every callback accepted at `(DIV,BOT)` has an exact witness. For a tree
  of weight n use the n-fold composition of `(lower,K)`. Its retraction
  applies its argument to n TOPs. A simultaneous induction on source
  weight and output padding proves that one n works for all occurrences.
  Increasing the section from BOT to the corresponding K stack preserves
  success. See `strict_callback_approx` and `div_bot_exact_callback`.
- Exact cancellation works under any monotone continuation, including one
  with further uses of the same pair. Source admissibility bounds
  `r (s x)` by x; the exact witness makes them equal. No independent choices
  of witnesses are made for x, the continuation, or its pair occurrences.
- The same rule handles joined section results. Monotonicity gives
  `s x ⊔ s y ≤ s (x ⊔ y)`, so an arbitrary admissible source has
  `r (s x ⊔ s y) ≤ x ⊔ y`. Generated exact witnesses restore equality.
  `SectionTree` extends this to finite trees of joins, BOT, and `s x` leaves.
  The pulled-back tree has no larger weight. Source join preservation is
  never assumed.
- A section used at the wrong arity has a uniform exact witness. `R S` has
  the lower/K witness. For `R (S x y₁ … yⱼ)`, j > 0, compose push/pull with
  j copies of lower/K. Then

  ```text
  R q = q TOP…TOP BOT,        S x = Kʲ (pull x),
  R (S x y₁ … yⱼ) = TOP.
  ```

  The witness depends on j before any argument values are supplied.
- Arity clashes also cross arbitrary binders (`Archive/WrappedArityClashes.lean`).
  If an argument to R has k leading binders and then calls S with a payload
  and j further arguments, k ≠ j has an exact generated witness. The payload,
  bound arguments, and pending arguments may all depend on the shared pair.
  For j > k, post-lift the existing arity clash k times; for j < k, a
  sufficiently deep post-lift of push/pull keeps its guard available beyond
  the pending arguments. In the balanced case j = k, a payload with a
  bound-variable head has the uniform lower/K witness. General balanced
  payloads remain open.

## Precise remaining head premise

`Archive/ExactCallbackInduction.lean` proves that the remaining sufficient premise is

```text
for every b : Bohm 2 and bs : BohmArgs 2 with b[DIV,BOT] = BOT,
  the callback R (b[R,S]) bs[R,S] has ExactMayCovered.
```

All other tree constructors and head cases are discharged by the rules
above. `ADefinable_of_residual_heads` is conditional on this premise;
it is not a proof of A.

Several subcases of the premise are already covered by arity clashes and
section-tree pullback. The unresolved work is to combine these rules for
an arbitrary first argument while retaining the same pair through its
internal lambdas, nested retraction calls, and joins. Replacing a balanced
prefix `R (S x)` when it has pending arguments may expose beta reduction;
normalization can increase tree weight. A weight induction that assumes
this step decreases weight would be invalid. A complete witness extraction
procedure remains to be proved, but the computational measure below now
justifies cancellation independently of tree size.

`Head/SpineInversion.lean` supplies the semantic part of the computational
invariant. A symbolic variable-headed expression uniformly below the
canonical identity spine must have the same head and arity, and every
argument is uniformly below its corresponding variable. The arguments
need not be normal: finite readback followed by demand completeness
extends the checked eta comparison to arbitrary head expressions.

`Clocked/Projection.lean::admissible_cancel_cost` proves that cancellation
of `r (s x)` strictly shortens every successful head computation, with the
same pending arguments. `CostDemand` relates supplied argument programs
while bounding target computation length, retaining duplication and other
interactions. `Clocked/Strictness.lean::admissible_argument_cost` also gives
a smaller successful computation of the input of a retraction, under a
finite TOP probe. These results hold for every admissible source pair;
there is no generated-pair or A completeness premise.

`Archive/PairHeadInduction.lean` now carries out the computation-length induction
for symbolic machine states. Head capture handles all ordinary SKJ head
computation, including normalization that increases syntax size. A section
head has an exact witness. At a retraction head, the DIV-visible case and
uniform cancellation contexts and joined `R (S x ⊔ S y)` cases are discharged,
with all pending arguments kept in the same witness. The remaining premise
`ResidualRetractionStep` concerns a first argument that becomes BOT at
DIV/BOT and is neither of these forms. `ADefinable_of_retraction_step` is conditional on
this premise; the remaining witness lifting is not proved.

`ContextCancellation.lean` packages the uniform rule. For a finite context
P(R,S;x), suppose `r P(r,s;x) ≤ x` for every admissible source and equality
holds for every exact pair. The source call then has a strictly smaller
successful computation of x with the same pending arguments, and the exact
induction witness restores the whole context. Direct cancellation, nested
`Rⁿ (Sⁿ x)`, and closed identity wrappers have checked certificates. This
uses a semantic context law, not an assumption that every balanced use has
such a law; the example below shows why that distinction matters.

The joined case uses `JoinedHeadSpine.lean`: identify the two possible heads,
invert the resulting identity spine, and recover the argument bounds by
monotonicity. `Clocked/SectionJoin.lean` then proves that a successful source
computation of `r (s x ⊔ s y)` yields a strictly shorter successful computation
of x or y with the same pending arguments. `Pair/HeadJoin.lean` applies the
induction hypothesis to that branch and restores the entire joined callback
at its one exact generated witness. There is no independent choice of pairs
for the two branches.

`DeflationJoin.lean` strengthens the source join rule: every definable map
below I preserves binary joins. Thus for every admissible source pair,

```text
r (s x ⊔ s y) = r (s x) ⊔ r (s y).
```

No linearity hypothesis on r or s is needed. A section tree pulled back
to c evaluates under r to `(r ∘ s) c`, even for a nonlinear source r.

`DeflationCore.lean` gives one further source constraint. Every nonzero
definable e ≤ I fixes `Kⁿ x` for every x at some n and all larger arities;
in particular `lowerⁿ ∘ e ∘ Kⁿ = I`. A nonzero finite
eta projection has an I leaf along its result spine, and that spine supplies
n; Böhm approximation extends the result to arbitrary e. Thus a nonzero
admissible composite has the exact source core
`(lowerⁿ ∘ r, s ∘ Kⁿ)`. This does not say the new pair is generated or covers
the original observation, and therefore does not finish reconstruction.

For the complementary case `r ∘ s = BOT`, `ZeroCompositeDensity.lean`
proves a whole-context density theorem. Set `P = s TOP`. Then `r P = BOT`
and `s ≤ K P`. Every input q observed by r lies outside the ideal below P,
so a separating stack yields a Boolean-valued, join-preserving retraction
which kills P and returns TOP at q. Finite joins of these tests still kill
P. Directed context continuity therefore supplies one such test retaining
every duplicated use in the original Church-pair observation, with section
K P. Both fields preserve joins. This rules out a join-preservation
obstruction within the entire zero-composite class, including the nonlinear
stress family. It does not prove original generation: the tests are
selected by a bottom condition, and no effective enumeration is supplied.

The stronger constant-spine statement resolves a nonlinear source join
class in `ArityJoin.lean`. If r calls its first input with j arguments under
n binders, n ≠ j, every section simultaneously admissible for I and r is
BOT. Substituting a long constant spine makes all j arguments irrelevant;
admissibility would compare two unequal constant arities. Thus every
admissible `(I ⊔ r,s)` is bounded by DIV/BOT, even when r's arguments depend
on its input. This includes `I ⊔ δ`.

`AritySections.lean` proves the converse existence statement. A balanced
head is bounded by the TOP mask at its arity, whose BOT mask section is
nonbottom. The mask pair is in the original generated family, constructed
by arrow lifting BOT/TOP. Thus a single head shares a nonbottom section
with I exactly when its binder and argument counts agree. This is an
existence classification, not coverage of every balanced admissible pair.

One balanced nonlinear class is fully covered in `Archive/SquaringJoin.lean`:

```text
Admissible (I ⊔ (λf. f ∘ f)) s  iff  s ≤ λf x. f BOT.
```

For a finite eta projection `a → b`, if both a and b are nonzero, a long
constant spine is fixed by both. Substituting the corresponding constant
function into squaring would compare a threefold constant arity with a
twofold one, contradicting `constant_spine_arity_eq`. Thus every surviving
argument projection is BOT. Finite projection factorization bounds every
admissible s by the displayed mask. The matching TOP mask dominates both
retraction branches, giving one original generated pair for the whole class.

`Archive/IterationJoin.lean` extends this to every finite m ≥ 2, replacing squaring
by `f ↦ fᵐ`. Iterating a constant spine forces `(m + 1)M = 2M` at positive
M, hence m = 1, so every nonlinear iteration excludes nonzero argument
projections. The shared argument-erasure criterion is factored into
`ProjectionArgumentErasure.lean`. These are whole-class coverage theorems,
with the same greatest section for every m ≥ 2.

An elementary boundary follows: I and K have only BOT as a common definable
lower bound. Consequently `I ⊔ lower` has no definable right adjoint,
although I and lower individually do. A proposed rule taking arbitrary
joins of generated adjunctions must address this failure of definable
right-adjoint closure; the existing DIV/BOT seed covers this example.

## A boundary on balanced witness lifting

`Counterexamples/BalancedCallback.lean` checks the finite callback

```text
F(r,s) = r (λx. s x x) K I BOT.
```

The exact admissible source `(δ,K)`, δ x = x x, gives `F(δ,K) = I`.
For every exact pair p, however, `F(post p) = BOT`: the part before the
three pending arguments is exactly δ, and `δ K I BOT = BOT`. Thus lifting
a witness through a binder by post alone is insufficient even for this
balanced one-binder example. The original lower/K seed gives TOP, so this
is not an obstruction to the full candidate. A reconstruction step must
also allow the arity or composition moves that handle such recursive uses
of the abstract input.
