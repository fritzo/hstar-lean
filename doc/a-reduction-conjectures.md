# Conjectures for the generic-pair semantics of ABIND

These are the open obligations for the semantics proposed in
[a-reduction.md](a-reduction.md). Its §2 defines the extended syntax with
`ABIND r s. M` as a binder, call-by-name head reduction, and the
generic-pair rules for r and s. Pomagma's
`../pomagma-private/doc/type_constructor_design.md` cites these IDs in its
rule table, so do not renumber them. The checked claims C1–C6 are in
[a-reduction-audit.md](a-reduction-audit.md), and older links to anchors in
this file refer to that audit.

Status labels follow [ideas.md](ideas.md). Every conjecture below is open
unless stated otherwise.

## Target

**G5 (generic pair).** For every closed SKJA term M, i.e. SKJ with A as an
atom,

```text
M with A := λf. ABIND r s. f r s converges under the generic-pair rules
   ⟺   M with A := Atm converges in H*.
```

Scope: G5 compares closed terms in which r and s occur only bound by
ABIND. It assigns no H* meaning to free r or s. "Converges under the
generic-pair rules" is the may-convergence of head reduction in
a-reduction.md §2.

## Dependency plan

```text
G0 metatheory ──┬─> G1 conservativity ─┐
                ├─> G2 discharge       │
                ├─> G3 dominance ──────┼─> G5 generic pair ─> G7 reducer laws
                └─> G4 approximation ──┘
G6 Horn-clause route (alternative to G4)          G8 small families (side track)
E1 counterexample search: run first, alongside G0
```

**Next obligation:** E1 (prototype and adversarial search), then G0.1–G0.4.
Prove waypoints as conditional theorems that name their open premises. For
example, prove G5 from hypotheses `Dominance` and `Approximation` before
proving either.

## E1. Prototype and counterexample search

*Task, not a theorem.* Implement generic-pair head reduction with bounded
fuel, including the forwarding obligations, in a script. Compare
`ABIND r s. f r s x₁…xₙ` with:

- **lower bounds:** `f r′ s′ x₁…xₙ` for small admissible SKJ pairs, e.g. `(I,I)`, `(DIV,BOT)`, `(BOT,TOP)`, and the box pairs `(r_k, s_k)`;
- **upper bounds:** `f DIV TOP x₁…xₙ` (H1) and the laws pinned in `Test/Headlines.lean`.

Search adversarial bodies:

- bodies that measure the arity of `s x` and forge an image of s;
- bodies that η-expand or reorder the arguments of s-headed terms;
- bodies that apply r or s to themselves or to each other;
- bodies that place r and s in correlated argument positions (stuck forms).

A body for which the generic pair converges but no admissible pair is found
is a candidate counterexample to G4. Bounded search failure is not a proof.
A convincing candidate needs an upper-bound argument for A, e.g. through
H1–H3.

## G0. Metatheory

**G0.1 (head reduction).** Define the extended syntax, α-equivalence for
bound pairs, and nondeterministic call-by-name head reduction, including
extrusion, the r table, and forwarding obligations. Prove that on closed
SKJ terms this convergence equals the existing SKJ convergence after
compilation. *Hunch:* routine, since no binder is ever created from an SKJ
term.

**G0.2 (context lemma).** Applicative contexts `[·] N₁ … N_k`, with closed
arguments in the extended syntax, suffice for the extended observational
order ⊑ₓ.

**G0.3 (precongruence).** ⊑ₓ is preserved by λ, by application in both
positions, by join, and by ABIND.

**G0.4 (characterisation of r).** For every closed M in the extended syntax,
`r M ≃ ⊓{x | M ⊑ s x}`, and TOP if the set is empty. In particular:

- `r (s x) ≃ x`;
- r is strict and monotone, and preserves binary joins;
- r applied to another pair's section gives TOP.

Part of the task is to fix ⊑ in `M ⊑ s x` so that it agrees with the
operational clauses. That means ⊑ₓ, in which only r can tell s apart from a
free variable. The forwarding obligation `SEMI (λzᵢ. Nᵢ[TOP/zⱼ]) BOT` must
decide `Nᵢ ⊑ zᵢ` correctly even when Nᵢ itself contains r and s.

## G1. Conservativity

For closed SKJ terms M and N, `M ⊑ₓ N ⟺ M ⊑ N` in H* (`Behavior` order).
The direction ⇐ is the hard one. Contexts may supply r and s to M and N,
and r is not λ-definable from s, because a λ-term cannot test whether a
head is s. A natural approach treats s as a free variable, so that H* is
closed under substitution of open terms. The difficulty is that r inspects
whether a head is s.

G1 is not needed for the statement of G5. It is needed to use H* equations
between SKJ subterms, such as the existing A laws, inside generic
reductions.

## G2. Discharge

```text
ABIND r s. M ≃ M              if r, s ∉ FV(M)
ABIND r s. M ≃ M[TOP/s]       if r ∉ FV(M)
ABIND r s. M ≃ M[DIV/r]       if s ∉ FV(M)
```

These are a.theory laws for A, so under G5 they follow from
`aBind_constant` and its greatest-section and greatest-retraction
relatives. G2 asks for them directly in ⊑ₓ, so that the reducer may
discharge binders before G5 is proved. *Checked by hand, informally:*
without r, every s-headed term converges in every applicative context and
so behaves as TOP. Without s, r only receives terms with a different head,
so it acts as DIV. Other pairs' r′ and s′ may still occur: for example
`r′ (s x) = TOP = r′ TOP`.

## G3. Dominance

For every admissible SKJ pair (r′, s′) and every SKJ f and x₁…xₙ: if
`f r′ s′ x₁…xₙ` converges, then `ABIND r s. f r s x₁…xₙ` converges under the
generic-pair rules. Equivalently, A is below the generic interpretation.

Suggested proof: a simulation relating a generic term b to SKJ terms below
`b[r′/r, s′/s]`, by induction on the SKJ convergence derivation. Each
generic step is an upper bound of the interpreted step:

- cancellation corresponds to `r′ (s′ x) ⊑ x`;
- a forwarding obligation that yields BOT corresponds to `Nᵢ ⊑ zᵢ`;
- raising to TOP is trivially an upper bound;
- η is respected on both sides.

The key fact needed is that substitution preserves unsolvability, extended
to the generic rules: if `b[r′/r, s′/s]` converges, then b converges.

## G4. Approximation

For every SKJ f and x₁…xₙ: if `ABIND r s. f r s x₁…xₙ` converges under the
generic-pair rules, then some admissible SKJ pair (r′, s′) makes
`f r′ s′ x₁…xₙ` converge. With G0.2 and the head rule, this places the generic
interpretation below A in SKJA contexts.

This is expected to be the hard step. Suggested route:

1. Take a finite successful generic reduction.
2. Replace s by an SKJ marker that is fresh relative to f and to the
   observation, large enough that f cannot forge it within the observed
   depth.
3. Replace r by an SKJ retraction that recognises marker images up to finite
   η, counts arguments with a clock, and raises to TOP otherwise.
4. Prove `r′ ∘ s′ ⊑ I`, and that the SKJ run simulates the generic run.

Generalise the construction behind `Hereditary.closure_raw`
(see [hereditary-casts.md](hereditary-casts.md)) from typed bodies to
arbitrary bodies. Masks from the definability proof may be needed to make
the SKJ comparison finite.

## G5. Generic pair

G5 follows from G0.2, G3 and G4. State it in Lean first as a conditional
theorem, with G3 and G4 as named hypotheses.

## G6. Horn-clause route (alternative to G4)

Show that the generic interpretation `λf. ABIND r s. f r s` satisfies the
paper's four Horn clauses, then apply `Behavior.a_tfae`.

- **H1** (`a f ⊑ f DIV TOP`): substitute TOP for s, an upper bound, then
  apply G2.
- **H2** (`a B = I`): `ABIND r s. r ∘ s = I`, by cancellation and G2.
- **H3** (`a (λr s. g (f r s)) ⊑ g (a f)`): identifying the pairs of
  separate copies only lowers results, since
  `x = r (s x) ⊑ r (s′ x) = TOP`.
- **H4**: this is G3.

**Obstacle:** `Behavior.a_tfae` quantifies over elements of D. This route
therefore also needs some SKJ term observationally equal to the generic
interpretation, a definability theorem comparable to the construction of
`Atm`. Prefer G4 unless the leastness proof can be adapted to observations
in the extended syntax.

## G7. Reducer laws

Given G5, prove that every rule marked "equation under G5" in the design
doc's rule table is an observational equation. In particular:

- **Normal forms.** Every closed term of the extended syntax with a head
  normal form reduces to `λz₁…zₙ. h N₁…N_k` or to `λz₁…zₙ. ABIND r s. y N₁…N_k`, where y is a
  variable and both r and s occur in N₁…N_k.
- **Old laws as instances.** Re-derive C1.1–C1.3, C3.1, C3.2, fusion, T2.4
  and the a.theory laws from the rules. The existing Lean theorems then act
  as regression tests.

## G8. Small families (side track; the paper's Problem 6)

**G8.1.** The box pairs `s_k x = λz₁…z_k. z_k x` and `r_k b = b TOP … TOP I`,
with k − 1 copies of TOP, satisfy `r_k ∘ s_k = I`. Their join
`⊔_k ⟨r_k, s_k⟩` therefore lies below A. *Checked by hand.*

**G8.2.** That join is strictly below A. *Hunch:* r_k ignores arity
mismatches and cannot detect forged boxes. No separating body is known; E1
should look for one.

**G8.3.** Is there an explicit, decidable SKJ family of pairs, with arity
clocks and finite η-checks, whose join equals A without certificates? A
uniform construction proving G4 would give one, and with it a small term
for A.

## Checked by hand

**`ABIND r s. ⟨r TOP, s BOT⟩ = ⟨TOP, TOP⟩`.** This complements T2.3. The
proof by box pairs is in a-reduction.md §4. It is a short Lean target,
independent of the extended syntax, and needs only box-pair admissibility,
H1, and finite approximation of TOP.
