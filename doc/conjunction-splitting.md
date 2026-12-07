# Conjunction splitting

Characterizes when a single behavior `c` can compute the convergence
conjunction of two classes `X₁, X₂ : Set Behavior`:

```lean
def Splits (c : Behavior) (X₁ X₂ : Set Behavior) : Prop :=
  ∀ s₁ ∈ X₁, ∀ s₂ ∈ X₂,
    app (app c s₁) s₂ ≠ ⊥ ↔ s₁ ≠ ⊥ ∧ s₂ ≠ ⊥

def UniformlyKillable (X : Set Behavior) : Prop :=
  ∃ n, ∀ s ∈ X, applyList s (List.replicate n ⊥) = ⊥
```

## Checked results (`Hstar/ConjunctionSplitting.lean`)

- **Binary characterization (`exists_splits_iff`):** When `⊥ ∈ X₁` and
  `⊥ ∈ X₂`, `(∃ c, Splits c X₁ X₂) ↔ UniformlyKillable X₁ ∨ UniformlyKillable X₂`.
- **No universal conjunction:** No behavior splits a class containing `⊥`
  together with `⊤` or with every last projection `πₘ = λx₁…xₘ. xₘ`.
- **Principal ideals & casts:** The largest uniformly killable classes are
  principal ideals `↓ (K^n ⊥)` (at depth `n`), and casts such as `SEMI`
  collapse inputs into a killable class.
