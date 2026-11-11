# A as fresh-name generation: a proposed operational semantics

**Status: proposal.** Nothing in this file is checked in Lean. Claims carry
the labels of [ideas.md](ideas.md): *Checked by hand* means a short
calculation given here; *Hunch* means plausible but unchecked. The open
obligations are numbered G0–G8 in
[a-reduction-conjectures.md](a-reduction-conjectures.md). The earlier
claims C1–C6, proved or refuted, are in [a-reduction-audit.md](a-reduction-audit.md).

## Summary

Add to the λ-join calculus a call-by-name name binder `νσ`, the name `σ`
itself as an atom, and for each name a primitive `ρ_σ`. Define

```text
G = λf. νσ. f ρ_σ σ.
```

The section is the fresh atom `σ`. The retraction `ρ_σ` is its greatest left
inverse: it returns `x` on `σ x`, recognised up to η, returns `⊥` on `⊥`, and
returns `⊤` on everything else. **Main conjecture (G5):** G and A are
observationally equal in every name-free context.

If G5 holds, `A x` has a deterministic operational meaning for every x,
apart from the join choices that already exist. It needs no type codes, no
enumeration of pairs, and no certificates. Every binder law already proved
for A becomes either a reduction step or a rule for discarding unused
names (§5).

## 1. Requirements

- **Arbitrary arguments.** `A x` must reduce for every x, as Pomagma's
  wild-term reducer requires (`../pomagma-private/doc/type_constructor_design.md`).
- **Soundness and adequacy.** For closed SKJ terms, convergence in the new
  semantics must agree with convergence in H*.
- **Search is unavoidable.** By the head rule `aConstructor_head_le_iff`,
  `A f x⃗` converges iff some admissible pair makes `f r s x⃗` converge.
  This is Σ⁰₁, and `Atm` is a semi-decision procedure for it. A complete
  semantics is therefore a may-convergence semantics. A terminating rewrite
  system must have stuck normal forms. The proposal keeps stuck forms, but
  gives them a meaning: they are Böhm trees with name binders (§5).
- **Reference semantics.** The choice rule `A → ⟨r,s⟩`, ranging over the
  certified masked pairs, is already sound and adequate by Theorem 1 and
  density. It is useless for computation because it guesses blindly. G is
  meant to replace that guessing with one generic pair.

## 2. The calculus Λν

### Syntax

```text
M, N ::= x | λx.M | M N | M ⊔ N | σ | ρ_σ | νσ.M
```

Names σ, τ, π range over an infinite set, separate from variables. `νσ.M`
binds both σ and ρ_σ, up to α-renaming. A term is *name-free* if it contains
no name, ρ, or ν. Closed name-free terms are the SKJ terms. `⊤ = Y K` and
`DIV = V K` are the usual terms.

### Head reduction (call by name)

| Rule | Meaning |
|---|---|
| `(λx.M) N → M[N/x]` | β; may copy a `νσ.N`, so each copy generates its own name |
| `(M ⊔ N) P → M P ⊔ N P`, and a join converges if either side does | may-choice |
| `(νσ.M) N → νσ.(M N)`, with σ ∉ N after renaming | head-context law |
| `νσ.M`: head-reduce M, treating σ as an atom | ν is transparent to head reduction |
| `ρ_σ M`: head-reduce M, then apply the ρ rules below | ρ is strict |

Head normal forms are `λz⃗. h M⃗`, where h is a variable, a name, or a
partially applied `ρ_σ`. A closed term **converges** if some choice of join
branches reaches a head normal form. In particular, `σ M⃗` converges for
every list M⃗. To any observer without ρ_σ, σ behaves like ⊤.

### The retraction ρ_σ

Let M reduce to the head normal form `λz₁…zₙ. h N₀ N₁ … N_k`.

| Head form | `ρ_σ M` |
|---|---|
| M diverges | diverges (⊥) |
| `h = σ` and `k = n` | `N₀[⊤/z⃗] ⊔ ⨆ᵢ Mis(Nᵢ, zᵢ)` |
| `h = σ` and `k ≠ n` | `⊤` (wrong arity, even after η) |
| any other h: another name τ, a bound `zᵢ`, a ρ, or a λ-only value | `⊤` |
| M is a join | `ρ_σ` distributes over it |

`Mis(N, z)` searches for evidence that `N ⋢ z`, comparing Böhm trees up to
η. Instantiate z with a fresh probe name π, head-reduce N, and then:

- if N diverges, Mis diverges;
- if N reduces to `λw₁…w_m. π Q₁…Q_m`, recurse on each Q_j with fresh probes for the w_j, and join the results;
- otherwise, Mis gives `⊤`.

So Mis converges, to ⊤, exactly when some finite head path shows that N
does not η-forward z. Infinite η-expansions of z are never refuted.

The substitution `N₀[⊤/z⃗]` handles a contents term that mentions the
abstracted variables. The least x with `N₀[z⃗] ⊑ x` for all z⃗ is
`N₀[⊤/z⃗]`, by monotonicity. In the common case z⃗ does not occur in N₀.

**Intended characterisation (G0.4).** `ρ_σ M` is the least x with
`M ⊑ σ x`, and is ⊤ if there is none. Here ⊑ is Böhm-tree inclusion up to
η, with σ treated as a free variable. Consequently `ρ_σ (σ x) = x` exactly.
Also ρ_σ is strict and preserves joins, `ρ_σ ⊑ DIV` once σ is replaced by
⊤, and `ρ_σ (τ x) = ⊤` for τ ≠ σ.

### Observation

`M ⊑ν N` iff for every closed Λν context C, `C[M]` converges implies
`C[N]` converges. Contexts may create names of their own, but cannot
mention a name bound inside M. Conservativity (G1) asks that ⊑ν agree with
H* on SKJ terms.

## 3. Why the generic pair should be maximal

- **It respects η.** A tamper rule `σ x y → ⊤` would break η:
  `λz. σ h z` is η-equal to `σ h`, but would become `⊤`. Treating σ as a
  free variable keeps every H* equation between name-free subterms. That is
  why ρ_σ needs the η-aware Mis monitor.
- **It cannot be forged.** Name-free code cannot produce a σ-headed term.
  Any value reaching ρ_σ without having come from σ is raised to ⊤.
- **It looks like ⊤ from outside.** A value `σ x` converges under every
  applicative context, so σ dominates every section for observers without ρ_σ.
  Given σ, ρ_σ is the greatest possible retraction.
- **Upper simulation (route to G3).** Interpret σ as s and ρ_σ as r, for any
  admissible SKJ pair. Each Λν step is then an upper bound of the
  corresponding SKJ behaviour: `ρ_σ (σ x) → x` matches `r (s x) ⊑ x`, a
  raise to ⊤ is trivially an upper bound, and η matches η. Together with
  the fact that substitution preserves unsolvability, this suggests
  `f r s ⊑ G f`.
- **Lower approximation (route to G4).** Each finite observation of G f
  should be reproduced by one admissible SKJ pair made of fresh enough
  markers. The hereditary binding proof (`Hereditary.closure_raw`) already
  builds such pairs for typed bodies: markers for bound variables, a clock
  that detects the number of arguments, and finite η-comparison. With real
  names, the same construction should become uniform in f.

## 4. Agreement with known results

All entries are *checked by hand* in Λν, assuming the ρ_σ characterisation
G0.4 and the precongruence G0.3.

| Known fact (theorem) | In Λν |
|---|---|
| Head rule `A f x = ABIND r s. f r s x` | ν-extrusion `(νσ.M) N → νσ.(M N)` |
| C1.1 NUWRAP (`aBind_head`) | ν is transparent to head reduction |
| C1.2 constant body (`aBind_constant`) | discard an unused name (G2) |
| C1.3 strict sharing (`aBind_duplicate_strict`) | Shared: `ρ_σ (σ ⊥) = ⊥`. Copied by β, so independent: `ρ_σ (τ ⊥) = ⊤` |
| H2, `A B = I` and fusion `ABIND r s. f (r∘s) = f I` | `ρ_σ ∘ σ = I` exactly, then discard the name |
| `ABIND r s. f r = f DIV` | σ unused, so substitute `ρ_σ := DIV` (G2) |
| `ABIND r s. f s = f ⊤` | ρ_σ unused, so substitute `σ := ⊤` (G2) |
| `ABIND r s. f (s∘r) = f ⊤` | `λx. σ (ρ_σ x)` gives a σ-headed term on every argument, so it is ⊤-like to name-free f |
| T2.4 indexed words (`AIndexedRewriting.confluent`) | name equality: `ρ_σ (σ w) → w`, `ρ_σ (τ w) → ⊤` |
| C2.3 non-confluence (`upper_rewriting_not_confluent`) | does not arise: σ is an atom and is never weakened to ⊤ |
| C3.1 section at head gives ⊤ | `νσ. λz⃗. σ N⃗` converges under every context |
| C3.2 `ABIND r s. λy. y (s M) = λy. y ⊤` | `σ M` is ⊤-like to the name-free y |
| Remark in §4 of the paper: `A c ⊥ ⊤ ⊥ = ⊥` with `c r s = K (K I) ⊔ r∘s` | `K (K I) ⊥ ⊤ ⊥ ⊔ ρ_σ (σ ⊥) ⊤ ⊥ = ⊥` |
| SEMI cases (eq:semicases) | `SEMI K`: `ρ_σ (λb. σ h)` has `k = 0 ≠ n = 1`, giving ⊤. `SEMI I = I` and `SEMI ⊥ = ⊥` directly |
| Church cast raises `λh x. x x` to ⊤ | `ρ_σ (σ x (σ x))` has `k = 1 ≠ n = 0`, giving ⊤ |
| Church numerals are fixed | each `ρ_σ (σ …)` cancels |

### Worked example: T2.3 is not a paradox

T2.3 (`coherent_rejection_counterexample`) shows that no admissible pair
has both `r ⊤ = ⊤` and `s ⊥ = ⊤`. In Λν,

```text
G (λr s. ⟨r ⊤, s ⊥⟩) = νσ. ⟨ρ_σ ⊤, σ ⊥⟩ ≃ ⟨⊤, ⊤⟩,
```

because σ ⊥ is not ⊤ but is ⊤-like to anyone without ρ_σ.
*Checked by hand:* A agrees. The upper bound `⟨⊤,⊤⟩` follows from H1. For
the lower bound, use the box pairs

```text
s_k x = λz₁…z_k. z_k x        r_k b = b ⊤ … ⊤ I    (k − 1 copies of ⊤)
```

They satisfy `r_k ∘ s_k = I`, and `r_k ⊤ = ⊤`. Also
`s_k ⊥ ⊒ λz₁…z_k. ⊥`, which is the depth-k Böhm approximant of ⊤.
Every successful observation uses a finite approximant, so some k
reproduces it. This example shows that the obstruction in T2.3 is about
exact values, not about observations. Finite approximations of
"sealed" values are exactly what A provides.

## 5. Consequences for a reducer

Each of the following is an equation, given G5.

```text
A                    →  λf. νσ. f ρ_σ σ
(νσ.M) N             →  νσ. M N                       σ ∉ N
νσ. λx.M             →  λx. νσ. M
νσ. (M ⊔ N)          →  νσ.M ⊔ νσ.N
ρ_σ (λz⃗. σ X z⃗)      →  X                              z⃗ ∉ X; general form in §2
ρ_σ (non-σ HNF)      →  ⊤
νσ. M                →  M                              σ, ρ_σ ∉ M
νσ. M                →  M[⊤/σ]                         ρ_σ ∉ M
νσ. M                →  M[DIV/ρ_σ]                     σ ∉ M
```

- **Stuck forms are normal forms with names.** A body stays stuck only as
  `λz⃗. νσ. y N⃗`, where both σ and ρ_σ occur in N⃗ and y is an argument
  variable. These are Böhm trees with name binders, comparable to
  restrictions in π-calculus normal forms. Comparing them is Π⁰₂, like any
  H* comparison.
- **Rejection becomes local.** A wrong head reaching ρ_σ gives ⊤ at that
  point. Pomagma's design doc treats rejection as a global search for one
  witness pair. Under this semantics the generic pair is that witness for
  every body.
- **Fusion needs no syntactic checker.** It is β plus cancellation. The
  `Fused` grammar (T2.5) becomes a sufficient condition for discarding the
  name early.
- **Canonical names.** Hash-consing needs canonical names, for example de
  Bruijn levels for ν. Commuting independent binders (T2.2,
  `Behavior.aBind_comm`) is name permutation.
- **Interaction nets become exact.** Pomagma's design doc set aside indexed
  r/s agents because annihilation is exact only for embedding–projection
  pairs. The generic pair satisfies `ρ_σ ∘ σ = I` exactly, so
  `ρ_σ`/σ annihilation is an equation.

## 6. Risks

- **Forging (G4).** f can measure the arity of `s x` and build a fake image
  of the section. Approximating pairs must therefore be chosen per
  observation, fresh relative to f. A single uniform SKJ family probably
  fails. *Hunch:* the box family is strictly below A (G8).
- **The η monitor.** ρ_σ depends on Mis, a parallel semi-decision. G0.4
  must show that the operational clauses give a monotone function equal to
  the infimum characterisation, including bodies with joins and other
  names.
- **Conservativity (G1).** Λν contexts may contain names and ρ primitives.
  ρ_σ is not λ-definable even with σ free, since λ-terms cannot test
  whether a variable is σ. So it is not obvious that H*-equal SKJ terms stay
  interchangeable in Λν.
- **Generativity.** The semantics relies on call-by-name β copying a ν
  before it generates a name. Adding sharing or call-by-need to the
  semantics would change C1.3.

## 7. Related work

- Pitts and Stark (1993), "Observable properties of higher order functions
  that dynamically create local names", MFCS: the ν-calculus.
- Abramsky, Ghica, Murawski, Ong and Stark (2004), "Nominal games and full
  abstraction for the ν-calculus", LICS.
- Sumii and Pierce (2004), "A bisimulation for dynamic sealing", POPL.
- Ahmed, Findler, Siek and Wadler (2011), "Blame for all", POPL: `νX`
  moves through λ but not into arguments; blame corresponds to ⊤ here.
- Neis, Dreyer and Rossberg (2011), "Non-parametric parametricity", JFP:
  fresh names and sharing.
- Gabbay and Pitts (2002), "A new approach to abstract syntax with variable
  binding", FAC: nominal techniques.
- de'Liguoro and Piperno (1995): H* with nondeterminism, the order used for
  ⊑ with σ treated as a free variable.
