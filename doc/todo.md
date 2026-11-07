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
