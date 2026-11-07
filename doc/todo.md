# Remaining proof tasks

Unresolved tasks from Pomagma's operational A design. The proved and
refuted tasks, exact theorem names, counterexamples, and review commands
are in [the operational task audit](operational-task-audit.md).
`ABIND r s. M` means `A (λr s. M)`, and `Tσ` is the raw polynomial cast
with erasure `Eσ`.

**T1.3 (generic repaired candidate).** Give an explicit finite syntactic
repair on head normal forms with

```text
Tσ x = candσ x ⊔ SEMI (Eσ x) BOT.
```

The existing finite-tree rounding proof supplies semantic constructor
witnesses. The remaining work is a syntax algorithm and an exact contract
on every source, including rejection; see the audit's reducer section.

**T2.5 (syntactic fusion).** Give a recognizable criterion, stable under
copying beta steps, for bodies `f (r ∘ s)` with r and s not free in f.
The target conclusion is the checked `aBind_fusion` law. Specify the
syntax/certificate invariant before claiming beta stability.

**T3.4 (Church closure).** Prove or refute
`Hereditary.TypedOutputCover ChurchNumeral.typeCode`, and then the
corresponding premise for general hereditary codes. Preserve a shared
finite witness through the whole observation context. See
[hereditary-casts.md](hereditary-casts.md).

**T4.1 (mixed composition).** Decide when an arrow code composed with a
polynomial code is a closure, and when μ codes compose to closures.
The matching typed-payload-map subclass is settled; arbitrary mixed
arrows and recursive codes remain.

**T4.2 (typing soundness).** Specify a cast-inserting term translation for
System F through V, and prove
`Γ ⊢ a : A ⇒ ⟦A⟧ ⟦a⟧ = ⟦a⟧`, including its environment and substitution
contracts. Plain erasure fails by `IsClosure.arrow_identity_iff`.

**T4.3 (no universal retraction).** Prove or refute nonexistence of a
behavior p satisfying all three conditions:

```text
p p = p
∀ x, p x ∘ p x = p x
∀ x, x ∘ x = x → p x = x.
```

The target is this concrete contextual quotient; a nonexistence result in
a different domain model requires an explicit transfer theorem.
