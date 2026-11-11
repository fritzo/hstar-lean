# Conjectures for A as fresh-name generation

These are the open obligations for the semantics proposed in
[a-reduction.md](a-reduction.md). Read §2 of that file for the calculus Λν,
the binder `νσ`, and the retraction `ρ_σ`. The earlier claims C1–C6, now
proved or refuted, are in [a-reduction-audit.md](a-reduction-audit.md).
Their numbering is unchanged, and older links to anchors in this file
refer to that audit.

Status labels follow [ideas.md](ideas.md). Every conjecture below is open
unless stated otherwise.

## Target

**G5 (generic pair).** For every closed name-free (SKJ) context C,

```text
C[G] converges in Λν   ⟺   C[A] converges in H*,      where G = λf. νσ. f ρ_σ σ.
```

Scope: the statement compares only closed name-free contexts. It does not
claim that names have any meaning in H*. "Converges in Λν" is the
may-convergence of head reduction defined in a-reduction.md §2.

## Dependency plan

```text
G0 metatheory ──┬─> G1 conservativity ─┐
                ├─> G2 name GC         │
                ├─> G3 dominance ──────┼─> G5 generic pair ─> G7 reducer laws
                └─> G4 approximation ──┘
G6 Horn-clause route (alternative to G4)          G8 small families (side track)
E1 counterexample search: run first, alongside G0
```

**Next obligation:** E1 (prototype and adversarial search), then G0.1–G0.4.
Prove waypoints as conditional theorems that name the open premises. For
example, prove G5 from hypotheses `Dominance` and `Approximation` before
proving either.

## E1. Prototype and counterexample search

*Task, not a theorem.* Implement Λν head reduction with bounded fuel,
including Mis, in a script. Compare `G f x⃗` with:

- **lower bounds:** `f r s x⃗` for small admissible SKJ pairs, e.g. `(I,I)`, `(DIV,⊥)`, `(⊥,⊤)`, and box pairs `(r_k, s_k)`;
- **upper bounds:** `f DIV ⊤ x⃗` (H1) and the laws pinned in `Test/Headlines.lean`.

Search adversarial bodies:

- bodies that measure the arity of `s x` and forge an image of s;
- bodies that η-expand or reorder the arguments of σ-headed terms;
- bodies that apply `r` or `s` to themselves or to each other;
- bodies that place `r` and `s` in correlated argument positions (stuck forms).

A body for which G converges but no admissible pair is found is a
candidate counterexample to G4. Bounded search failure is not a proof. A
convincing candidate needs an upper-bound argument for A, e.g. via H1–H3.

## G0. Metatheory of Λν

**G0.1 (head reduction).** Define Λν syntax, α-equivalence for names, and
nondeterministic call-by-name head reduction, including ν-extrusion and the
ρ_σ and Mis rules. Prove: on name-free closed terms, Λν convergence equals
the existing SKJ convergence after compilation. *Hunch:* routine, because
no name is ever created from a name-free term.

**G0.2 (context lemma).** Applicative contexts `[·] N₁ … N_k`, with closed
Λν arguments, suffice for ⊑ν.

**G0.3 (precongruence).** ⊑ν is preserved by λ, application in both
positions, join, and ν. Application is monotone in its argument.

**G0.4 (ρ_σ characterisation).** For every closed Λν term M,
`ρ_σ M ≃ ⊓{x | M ⊑ σ x}`, and `⊤` if the set is empty. In particular:

- `ρ_σ (σ x) ≃ x`;
- ρ_σ is strict and monotone, and preserves binary joins;
- `ρ_σ (τ x) ≃ ⊤` for τ ≠ σ.

Here ⊑ in `M ⊑ σ x` should be ⊑ν, where only ρ_σ can tell σ apart from a
free variable. Part of the task is to fix this definition so that it
agrees with the operational clauses, including Mis and the substitution
`N₀[⊤/z⃗]`.

## G1. Conservativity

For closed SKJ terms M and N, `M ⊑ν N ⟺ M ⊑ N` in H* (`Behavior` order).
The direction ⇐ is the hard one. Λν contexts may supply names and ρ
primitives to M and N, and ρ_σ is not λ-definable. A natural approach
treats σ as a free variable, so that H* is closed under substitution of
open terms. The difficulty is that ρ_σ inspects whether a head is σ.

G1 is not needed for the statement of G5. It is needed to use name-free H*
equations, such as the existing A laws, inside Λν reductions.

## G2. Name garbage collection

```text
νσ. M ≃ M              if σ, ρ_σ ∉ M
νσ. M ≃ M[⊤/σ]         if ρ_σ ∉ M
νσ. M ≃ M[DIV/ρ_σ]     if σ ∉ M
```

*Checked by hand, informally.* Without ρ_σ, every σ-headed term converges
under every applicative context and so behaves as ⊤. Without σ, ρ_σ only
receives terms whose head is not σ, so it acts as DIV. The proof needs a
logical relation, because other names τ and their ρ_τ may still occur.
For example, `ρ_τ (σ x) = ⊤ = ρ_τ ⊤`.

## G3. Dominance (H4 for G)

For every admissible SKJ pair (r, s) and every SKJ f and x⃗:
`f r s x⃗` converges ⇒ `G f x⃗` converges. Equivalently, `A ⊑ G`.

Suggested proof: a simulation that relates a Λν term b to SKJ terms below
`b[s/σ, r/ρ_σ]`, by induction on the SKJ convergence derivation. Each Λν
step is an upper bound of the interpreted term:

- `ρ_σ (σ x) → x` corresponds to `r (s x) ⊑ x`;
- raising to ⊤ is trivially an upper bound;
- η is respected on both sides.

The key fact needed is that substitution preserves unsolvability, extended
to Λν: if `b[s/σ, r/ρ_σ]` converges then b converges.

## G4. Approximation (G ⊑ A)

For every SKJ f and x⃗: if `G f x⃗` converges in Λν, then some admissible
SKJ pair (r, s) makes `f r s x⃗` converge. With G0.2 and the head rule, this
gives `G ⊑ A` on name-free contexts.

This is expected to be the hard step. Suggested route:

1. Take a finite successful reduction of `G f x⃗`.
2. Replace σ by an SKJ marker that is fresh relative to f and the
   observation. The marker should be large enough that f cannot forge it
   within the observed depth.
3. Replace ρ_σ by an SKJ retraction that recognises marker images up to
   finite η, counts arguments with a clock, and raises to ⊤ otherwise.
4. Prove `r ∘ s ⊑ I`, and that the SKJ run simulates the Λν run.

Generalise the construction of `Hereditary.closure_raw`
(see [hereditary-casts.md](hereditary-casts.md)) from typed bodies to
arbitrary bodies. Masks from the definability proof may be needed to make
the SKJ comparison finite.

## G5. Generic pair

G5 follows from G0.2, G3 and G4. It should be stated in Lean as a
conditional theorem first, with G3 and G4 as named hypotheses.

## G6. Horn-clause route (alternative to G4)

Show that G satisfies H1–H4, then apply Theorem 1 (c ⇒ b),
`Behavior.a_tfae`.

- **H1** (`G f ⊑ f DIV ⊤`): substitute σ := ⊤, an upper bound, then G2.
- **H2** (`G B = I`): `νσ. ρ_σ ∘ σ = I` by G0.4 and G2.
- **H3** (`G (λr s. g (f r s)) ⊑ g (G f)`): identifying the names
  generated by separate copies only lowers results, since
  `x = ρ_σ (σ x) ⊑ ρ_σ (τ x) = ⊤`.
- **H4**: this is G3.

**Obstacle:** Theorem 1 quantifies over elements of D, so this route also
needs G ∈ D: some SKJ term is observationally equal to G. That is a
definability theorem comparable in size to the construction of `Atm`.
Prefer G4 unless the leastness proof can be adapted to observations made
in Λν.

## G7. Reducer laws

Given G5, prove in Λν that every rule in a-reduction.md §5 is an
observational equation. In particular:

- **Normal forms.** Every closed Λν term with a head normal form reduces
  to one of the shape `λz⃗. h N⃗` or `λz⃗. νσ. y N⃗`, where both σ and ρ_σ
  occur in N⃗.
- **Old laws as instances.** Re-derive C1.1, C1.2, C1.3, C3.1, C3.2,
  fusion, T2.4 and the laws of a.theory as consequences of the Λν rules.
  The existing Lean theorems then act as regression tests.

## G8. Small families (side track; the paper's Problem 6)

**G8.1.** The box pairs `s_k x = λz₁…z_k. z_k x` and `r_k b = b ⊤ … ⊤ I`,
with k − 1 copies of ⊤, satisfy `r_k ∘ s_k = I`. Their join
`B = ⊔_k ⟨r_k, s_k⟩` lies below A. *Checked by hand.*

**G8.2.** `B ⊏ A` strictly. *Hunch:* r_k ignores arity mismatches and fails
to detect forged boxes. No separating body is known yet; E1 should look for
one.

**G8.3.** Is there an explicit, decidable SKJ family, with arity clocks and
finite η-checks, whose join equals A without certificates? A positive
answer to G4 with a uniform construction would give one, and a small term
for A.

## Checked by hand

**`A (λr s. ⟨r ⊤, s ⊥⟩) = ⟨⊤, ⊤⟩`.** This complements T2.3. The proof by
box pairs is in a-reduction.md §4. It is a short Lean target, independent of
Λν, and a good first exercise. Its proof needs only box-pair admissibility,
H1, and finite approximation of ⊤.
