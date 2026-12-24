# Observing convergence in the extensional graph model

Which distinctions disappear when we keep only the contexts expressible
in a finite language? The answer depends on the operations available to
a context. In particular, small separated carriers suffice for typed
evaluation, but they can expose distinctions hidden by pure terms.

All theorem names below are relative to `Hstar.KappaDomain.KappaCard`.
See [the graph model](kappa-inductives.md) for the cardinal assumptions.
A graph is **closed** if applying the extensional closure leaves it unchanged.
Write `BOT` and `TOP` for the empty and full closed graphs, respectively,
and use juxtaposition for application. The symbols `S`, `K`, and `J` mean
substitution, the first selector and join. We write `I` for identity, `F`
for the second selector, and `Y` for Curry's least fixed-point combinator.
Let `p = Y J`, spelled `SkjlTerm.cap` in Lean.

## What the quotient guarantees

[ObsSyntax](../Hstar/KappaDomain/ObsSyntax.lean) fixes one common Tarski
universe with a sequence of valid level codes and a choice default at each
code. This makes each typed operation a single closed graph. The term
constructors add restriction, universal quantification, equality, choice
and level lookup to the three pure primitives and application. In
particular, `Y` is a derived expression. `diagonal_le` proves leastness by
induction on the atom queried in the closed diagonal. `SkjlTerm.denote_Y`
then identifies its denotation with the existing least fixed-point operator.

A term converges when its denotation differs from `BOT`. Its **profile**
is the set of terms that converge when applied to it. The quotient
[ObsQuot](../Hstar/KappaDomain/ObsQuot.lean) is the range of this map.
Thus equality of profiles implements the quotient without choosing a
normal form. The order is profile inclusion.

* `SkjlTerm.Context.bracketAbs_spec` compiles a one-variable context,
  including duplication and erasure, to a closed observer.
* `SkjlTerm.maximal` says every reflexive, application-compatible relation
  preserving convergence is contained in this order. This maximality
  depends on retaining the chosen observation.
* `SkjlTerm.transfer` and `ObsQuot.sound` transport inequalities and
  equalities of denotations of terms. Hypotheses about graph membership
  or graph order must still be discharged in the graph model.
* `ObsQuot.eta` proves the equation for syntactic eta expansion.
  `ObsQuot.joinO_isLUB` identifies application of `J` with the least
  upper bound in the quotient. The selectors remain distinct.

## Why the proposed bound fails

The equation `p a = p ⊔ a` holds for every closed graph `a`, where `⊔`
denotes join. In particular `I ≤ p` and `p BOT = p`. The graph `p` omits
the least atom, as shown in [ExtOrder](../Hstar/KappaDomain/ExtOrder.lean).
For a direct test of the proposed denotational bound take
`g = λb. b TOP`. Then `K g BOT I = TOP`, while `p g BOT I = p`.
This refutes the bound on `K` independently of any code assignment.
Since `K ≤ J`, the same bound fails for `J`. For `S`, the arguments
`I (K I) g BOT` give `TOP` when supplied to `S` and `p` when supplied to
`p`. Passing from graph order to contextual order requires a definable
observer.

[ObsProbe](../Hstar/KappaDomain/ObsProbe.lean) constructs such an observer.
The example uses one code, the first member of the already constructed
separated basis, for every level. Its first field is the stage that
checks all earlier stages. That empty test succeeds unconditionally, so
projecting this field returns `TOP`. In particular the first basis code
itself is outside the proposed bound.

Choose an atom absent from `p`, and let `c` be the closure of its singleton.
The sole carrier element is the test `r` that returns `c` on graphs
containing that atom and `BOT` otherwise. It satisfies `r ≤ I ≤ p`.
The choice operation on the constantly true predicate returns `r`
by its witness law. The default is immaterial. Thus the observer
`λx. r (x TOP)` succeeds on `p` and fails on `K p`.
[ObsConservativity](../Hstar/KappaDomain/ObsConservativity.lean) checks
the same two finite pure terms against the contextual observation model
`Behavior` of pure SKJ, where both denote the greatest behavior.
This counterexample refutes conservativity for unrestricted assignments.
It leaves open what happens under further constraints on level codes
and carriers.

## Reflection and recursion

[ObsOrder](../Hstar/KappaDomain/ObsOrder.lean) proves reflection using any
term denoting the greatest graph. If `f BOT` is observationally greatest,
then `K (f BOT) ≤ f` by monotonicity in the graph model, so `f` is
observationally greatest as well. Reflection of bottom uses exact detection
of the empty graph by `ObsQuot.ofTerm_eq_bot`.

The table records the results when the proposed term `p` replaces the
greatest graph. Every failure uses the same one-code assignment.
The combinators `B`, `S`, `C`, and `W` implement composition, substitution,
exchange and duplication. The [checked statements](../Hstar/KappaDomain/ObsReflection.lean)
include the side conditions on the second argument.

| Operation | Reflecting the proposed top | Reflecting bottom |
| --- | --- | --- |
| Application | `Probe.top_reflection_fails` | `Probe.bot_reflection_fails` |
| Composition | `Probe.compose_top_fails` | `Probe.compose_bot_fails` |
| Substitution | `Probe.subs_top_fails` | `Probe.subs_bot_fails` |
| Exchange | `Probe.tran_top_fails` | `Probe.tran_bot_fails` |
| Duplication | `Probe.w_top_fails` | Holds by `ObsQuot.w_reflect_bot` |

[ObsFixed](../Hstar/KappaDomain/ObsFixed.lean) gives two finite programs.

1. Let `x = Y (λz a. z ⊔ I)`. Then `x a = x ⊔ I`, so
   `x ≤ x BOT BOT` and `x` is nonempty. Leastness gives `x ≤ K p`.
   The observer above separates it from `p` and from the actual greatest
   class. See `Probe.loop_witness` and `Probe.completion_dichotomy_fails`.
2. Define `seed f = r (f c)` with `c = r TOP`. Then
   `seed f ≤ f (seed f)`. The program `y f = Y (λa. f a ⊔ seed f)`
   satisfies `y f = f (y f)` and returns a nonempty result at identity.
   Hence `y = S I y` and `y ≠ Y` in the quotient and after embedding.
   See `Probe.alternate_fixed`, `Probe.alternate_ne_Y` and
   `Probe.completion_nonunique`.

## Why union completion changes duplication

[ObsCompletion](../Hstar/KappaDomain/ObsCompletion.lean) is the complete
lattice of unions of profiles with the bottom profile included even at
the empty supremum. An observer ignoring its argument can succeed on
bottom, so its profile is nonempty. Embedding preserves and reflects order,
preserves bottom and commutes with application on all embedded inputs.

Consider the union of the two selector profiles. The observer
`λb. b (b BOT I) BOT` fails on both selectors and succeeds on any
definable common upper bound. Thus the definable lower approximants of
the union are **not directed**. The calculus join embeds strictly above
that union. See `no_common_approximant` and `join_not_sup`.

Application extended by taking the supremum over all pairs of definable
lower approximants distributes over argument unions. This breaks the
substitution law on arbitrary completed arguments for **every assignment**.
For the union of the selector profiles, applying the embedded `S I I`
gives the union of the profiles of `K K` and `F F`. Applying that union
of selectors to itself also permits the mixed result `K F`, which the
observer `λz. z BOT BOT I` distinguishes from both diagonal results.
See [ObsDuplication](../Hstar/KappaDomain/ObsDuplication.lean),
`ObsCompletion.S_fails_on_union`.

## Design choices left open

For a language that needs all ten reflection laws, keeping a denotable
greatest graph supplies the required hypothesis. Recovering the pure
equations would also require restrictions on the observers or the
admissible assignments. Changing only the basis of universe codes cannot
prove the denotational bound on the pure generators.

For a completion that respects duplication, one option to investigate is
to admit only directed families of definable approximants. The common
upper bound of two approximants would then supply one witness for both
uses of an argument. This changes the completion and would need its own
verification.

## Review

```sh
lake build Hstar.KappaDomain
lake env leanchecker Hstar.KappaDomain
lake test
```

The [headline tests](../Test/Headlines/KappaDomain.lean) pin statements
and axiom lists for the positive results and counterexamples.
