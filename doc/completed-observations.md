# Completed observation order

The advisor correctly identified a gap in the previous soundness statement:
a least upper bound among definable elements need not remain a least upper
bound in an arbitrary larger order. `ObservationCompletion.lean` proves the
needed transport directly for a concrete completion.

[Semantic tests and suprema](semantic-suprema.md) proves that only bottom
is compact, separates numerical totality from canonical Boolean streams,
and gives nondefinable suprema over all completed pairs.

## Construction and proved properties

A definable behavior has the solvability profile

```text
traces b = { args | b args is solvable }.
```

The context lemma shows that inclusion of profiles is exactly observational
order. Binary join becomes union, and BOT has the empty profile. A completed
element is a union of such profiles: every trace it contains is covered by
some definable profile contained in that element.

These elements form a complete lattice. Arbitrary suprema are unions;
infima are the greatest unions of definable profiles contained in the
intersection. The embedding sends b to its profile and preserves and
reflects order. Definable elements are join-dense.

The crucial further result is

```text
embed(fixed f) = ⨆ n, embed(f^n BOT).
```

It follows from the proved operational finite-unfolding theorem, at every
solvability stack. In particular, this property is proved rather than
inferred from order embedding or density.

`Completion.A` is the supremum of the embedded admissible Church pairs.
`A_eq_sSup_terms` verifies that this ranges over closed SKJ representatives.
`generatedPairs_sound` proves the finite candidate lies below this A,
against arbitrary completed upper bounds. The reverse inequality is
equivalent to the quotient-level completeness lemma.

`Completion.a_definable` proves `Completion.ADefinable`, the existence
of a finite closed SKJ witness. The witness is `Term.aConstructor`.
Its embedded denotation equals the specified supremum by
`Completion.aConstructor_eq_A`. Completeness of the original
`Term.generatedPairs` candidate remains open.

## Application and completed pairs

`Completion.app F X` is the supremum of `embed (Behavior.app f x)` over
concrete behaviors with `embed f ≤ F` and `embed x ≤ X`. Such approximants
are directed under binary join. By finite-observation continuity,
`app_iSup_embed` computes the same result from any nonempty directed
presentations of both operands. When both operands depend on one oracle,
`app_osem` combines their two indices into a single oracle approximant.

Apply the embedded composition and Church-pair combinators to completed
operands `R, S`. If `comp R S ≤ embed I`, then every concrete `r, s`
below them satisfies `r ∘ s ≤ I`. Their embedded pairs have supremum
`pair R S`, so it lies below A. Conversely, every embedded admissible
pair occurs in the completed family. Thus
`Completion.aConstructor_eq_sSup_completedPairs` identifies the same
finite SKJ term with the supremum over arbitrary completed pairs.

The equations for S, K and J hold for arbitrary completed operands by
`Completion.subs_apply`, `Completion.k_apply` and `Completion.j_apply`.
The [shared approximation](../Hstar/Oracle/CompletedLimits.lean) uses
the same approximant in both occurrences of the argument duplicated by S.
`Completion.ext_app` proves extensionality on this domain. Comparison
with a specified Scott/D∞ model remains open.

## Why not use the plain ideal completion automatically?

An ideal completion makes each principal ideal compact. It therefore need
not preserve an existing infinite supremum of the original order. For
example, in `Nat ∪ {∞}`, the finite integers have supremum ∞, but the union
of their principal ideals omits ∞, while the principal ideal of ∞ contains
it. An order embedding into this completion does not fix the discrepancy.

Thus the advisor's proposed ideal-completion shortcut needs an additional
argument or a completion that respects the specified observational covers.
The union completion above has the relevant preservation theorem explicitly.
