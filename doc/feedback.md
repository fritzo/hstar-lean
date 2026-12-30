# Moving proofs into program equality

A proved identity about all numbers can enter ordinary congruence
as an equation between finite programs. It may then be used in either
argument of application. The [guarded theory](guarded-arithmetic.md)
still translates every source derivation after any finite sequence
of sound exchanges. The proof allows new equations to identify
programs already carrying logical facts.
One [pointwise restriction rule](pointwise-restrictions.md) can
implement the entire exchange with additional equations.

## Three exact correspondences

Each of the following lines supports two positive Horn rules.
Read the equivalence as permission to infer either fact from the other.
The middle column shows the contents of a single unary proof fact.

| | Entailment | Program fact |
| --- | --- | --- |
| Global | `true |- eq(x,y)` | `x = y` |
| On data | `d |- eq(x,y)` | `G x = G y` |
| Zero sets | `Zero(x) |- Zero(y)` | `y ≤ DIV ∘ x` |

Here `x,y` are programs, `eq` compares their results at the current
argument and `|-` means entailment for every argument. The predicate
`d` recognizes the generated orbit and `G` is its comparison guard.
`Zero(x)` tests whether the result is the least behavior `BOT`.
`DIV` preserves `BOT` and sends every other input to the greatest
behavior. Write `∘` for composition. The order fact `u ≤ v` stands
for the equation `u ⊔ v = v`, with `⊔` denoting join.
The [equivalences](../Hstar/Oracle/GuardedExchange.lean) hold in the
completion. The direction of the last comparison matters. Whenever
`x` returns bottom, `y` must return bottom. Elsewhere the upper
bound on `y` is automatic.

## Why feedback is sound

A merge needs a proof in the state **before** the merge.
[Feedback.Reach](../Hstar/Oracle/FeedbackRules.lean) records the
history as two finite lists of raw terms and queries. All unqualified
Lean names below are relative to
`Hstar.Observation.Completion.Reflection.Feedback`.

* To import an equation, derive it by current program conversion.
  Record the corresponding entailment as an available fact.
* To export an entailment, derive it by the unary rules over the
  current quotient of programs. Record the corresponding equation
  in the congruence used for subsequent proofs.

The lists record evidence in the metatheory. The object theory needs
only the existing two unary predicates, ordinary equality and
application. Records can be checked by replay. No step asks a program
to decide semantic equality. Every closed fact imported at one step
has its own justification in an earlier state.

[Correct.models](../Hstar/Oracle/FeedbackValidity.lean) interprets
the current unary calculus whenever all recorded facts are sound.
The extensional meaning of a raw query is independent of the quotient
used to prove it. Thus even a proof whose middle key is matched through
a recent equality has to decode correctly. `Reach.correct` proves
the invariant by induction on the history. It applies to any subset
of the six clauses by `safe_of`. Extra clauses can be tested by
proving the two implications in `Safe` for the enlarged system.

## What can be exported?

[Log.compile](../Hstar/Oracle/FeedbackStrength.lean) gives the full
translation in every history. `Log.target_extend` ensures that the
target term itself is unchanged. `Reach.closed` checks the truth of
every closed source formula whose target is proved in a reachable
history, assuming the two orbit equations and sound background
equations.

[export_both](../Hstar/Oracle/FeedbackExport.lean) specializes a
universal arithmetic equality at the identity program and removes
the unused environment. Write `f,g` for the resulting two unary
programs. One export gives `G f = G g`. For any programs `p,q`,
[through_context](../Hstar/Oracle/FeedbackContexts.lean) uses this
inside `p (G f) q` and reads the result back into the logic.
The guard cannot in general be dropped. The theorem
`power_add_zero` instantiates this construction on the power set
hierarchy, using the source proof that adding zero changes nothing.

This is unbounded finite derivability. A bounded search also needs
each intermediate application to be available. Neither the example
nor the consistency theorem measures how often the rules fire or
how many genuinely new equations they discover.

## What can be removed?

All three imports can be deleted without changing the set of
provable equations or unary facts. This is a statement about
finite proofs of arbitrary length, in both directions.
[only_exports](../Hstar/Oracle/FeedbackReduction.lean) assumes the
following program equations in the initial congruence. Write
`CI x f = f x` for evaluation with `CI = C I`, `C f x y = f y x`
for argument exchange, and `I x = x` for identity.

```text
CI x ∘ C f      = f x
CI x ∘ CI       = x
x ⊔ BOT         = x
(x ⊔ y) ∘ z     = (x ∘ z) ⊔ (y ∘ z)
DIV ∘ BOT       = BOT
```

[erase](../Hstar/Oracle/FeedbackReduction.lean) adds exactly these
laws to any background and checks that they are sound. The first
two allow reading back from the guard. A data input supplies an
evaluation parameter shared by both functions. Applying the guard
equation there gives equality of their results. The last three
let equality substitution carry a comparison into the assumption
that the input is a zero. The join distributes in function position
only.

The main issue is how to remove steps that later proofs use.
[Respects.has](../Hstar/Oracle/FeedbackMap.lean) transports proofs
to another quotient when all recorded equations and facts follow
there. The proof maps the actual unary keys through the change of
congruence. [Reach.combine](../Hstar/Oracle/FeedbackSimulation.lean)
replays two histories in a common extension. Finally
[Implements.replay](../Hstar/Oracle/FeedbackReplay.lean) lifts a
replacement for one step to an entire history, even if the replacement
itself triggers further merges. It does not use a semantic completeness
assumption.

The [ground conversion proof](feedback-conversion.md) derives these
laws from two closed join equations added to the six audit equations.
