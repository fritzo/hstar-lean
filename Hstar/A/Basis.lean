module

public import Hstar.A.Leastness

/-! Consequences of the identity-seeded definition of A.

```text
A = Y λa. ⟨I, I⟩ ⊔ a (widen a)
```

- **Basis.** A is the join of one explicit admissible pair per width,
  obtained by widening `⟨I, I⟩` n times with `a := A`. Hence the head rule
  needs only these countably many pairs.
- **Fixed-point specification.** In the Horn specification `ASpec`, the
  clause for admissible pairs, whose hypothesis `r ∘ s ⊑ I` is Pi^0_2, may be
  replaced by the hypothesis-free inclusion `⟨I, I⟩ ⊔ a (widen a) ⊑ a`. -/

@[expose] public section

namespace Hstar.Observation.Behavior

open ASimpleIdentity (operator retract idSec)

theorem aConstructor_eq_fixed : aConstructor = fixed operator := by
  change Algebra.denote Term.aConstructor = _
  rw [Term.aConstructor_def]
  exact ASimpleIdentity.denote_term

/-! ### Basis -/

/-- The width-`n` basis pair: `n` widenings of `⟨I, I⟩` with `a := A`.
Its section is `s_n x y1 ... yn = ⟨...⟨⟨x,y1⟩,y2⟩...,yn⟩`. -/
def widthPair (n : Nat) : Behavior := Algebra.pair (retract aConstructor n) (idSec n)

theorem retract_admissible_of_le {a : Behavior} (ha : a ≤ aConstructor) (n : Nat) :
    Algebra.Admissible (retract a n) (idSec n) := by
  induction n with
  | zero => exact ASimpleIdentity.base_admissible
  | succ n ih =>
    exact ASimple.widen_admissible
      (((Completion.embed_le_iff _ _).mpr ha).trans_eq Completion.aConstructor_eq_A) ih

theorem widthPair_admissible (n : Nat) : Algebra.Admissible (retract aConstructor n) (idSec n) :=
  retract_admissible_of_le le_rfl n

theorem widthPair_le (n : Nat) : widthPair n ≤ aConstructor :=
  pair_le_aConstructor (widthPair_admissible n)

/-- A is the join of its basis pairs, in the completion. -/
theorem A_eq_iSup_widthPair : Completion.A = ⨆ n, Completion.embed (widthPair n) := by
  rw [ASimpleIdentity.A_eq_iSup_widths, ← aConstructor_eq_fixed]
  rfl

/-- Every observation of A is an observation of one basis pair. -/
theorem aConstructor_trace_widthPair (args : List Code) :
    args ∈ aConstructor.traces ↔ ∃ n, args ∈ (widthPair n).traces := by
  constructor
  · intro ha
    have h : Completion.embed aConstructor ≤ ⨆ n, Completion.embed (widthPair n) := by
      rw [← A_eq_iSup_widthPair]
      exact Completion.aConstructor_eq_A.le
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := h ha
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact (traces_le_iff _ _).mpr (widthPair_le n) hn

/-- The head rule over the basis: A f xs is bounded exactly when every
basis instance is bounded. -/
theorem aConstructor_head_le_iff_widthPair (f : Behavior) (xs : List Behavior) (z : Behavior) :
    applyList (app aConstructor f) xs ≤ z ↔
      ∀ n, applyList (app (app f (retract aConstructor n)) (idSec n)) xs ≤ z := by
  constructor
  · intro h n
    exact (aConstructor_head_le_iff f xs z).mp h _ _ (widthPair_admissible n)
  · intro h
    apply (traces_le_iff _ _).mp
    intro args ha
    obtain ⟨n, hn⟩ := head_trace_of_cover (B := widthPair)
      (fun args h => (aConstructor_trace_widthPair args).mp h) f xs ha
    rw [widthPair, pair_apply] at hn
    exact (traces_le_iff _ _).mpr (h n) hn

/-- The decoder remains exact with any sound lower approximation to A
in the forwarding checks. -/
theorem retract_exact_of_le {a : Behavior} (ha : a ≤ aConstructor) (n : Nat) :
    Algebra.comp (retract a n) (idSec n) = (Algebra.denote Term.identity : Behavior) := by
  induction n with
  | zero =>
    exact Algebra.identity_comp _
  | succ n ih =>
    apply Algebra.ext
    intro x
    change app (Algebra.comp (retract a (n + 1)) (idSec (n + 1))) x =
      app (Algebra.denote Term.identity) x
    rw [Behavior.comp_apply, Behavior.identity_apply]
    apply le_antisymm
    · exact (Algebra.admissible_iff _ _).mp (retract_admissible_of_le ha (n + 1)) x
    · rw [ASimpleIdentity.retract_succ_apply]
      apply le_sup_of_le_left
      let top : Behavior := Top.top
      have hs : app (app (idSec (n + 1)) x) top =
          app (idSec n) (Algebra.pair x top) :=
        ASimple.sectionStep_apply _ _ _
      have hi := congrArg (fun f => app f (Algebra.pair x top)) ih
      rw [Behavior.comp_apply, Behavior.identity_apply] at hi
      rw [hs, hi, ASimple.pair_kk]

/-- Every basis pair is an exact retraction and section. -/
theorem widthPair_exact (n : Nat) :
    Algebra.comp (retract aConstructor n) (idSec n) =
      (Algebra.denote Term.identity : Behavior) :=
  retract_exact_of_le le_rfl n

/-- Callbacks that agree on exact pairs have the same value under A. -/
theorem aConstructor_eq_of_eq_on_exact_pairs (f g : Behavior)
    (h : ∀ r s, Algebra.comp r s = Algebra.denote Term.identity →
      app (app f r) s = app (app g r) s) : app aConstructor f = app aConstructor g := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff_widthPair f [] _).mpr
    intro n
    change app (app f (retract aConstructor n)) (idSec n) ≤ app aConstructor g
    rw [h _ _ (widthPair_exact n)]
    exact (aConstructor_head_le_iff_widthPair g [] _).mp le_rfl n
  · apply (aConstructor_head_le_iff_widthPair g [] _).mpr
    intro n
    change app (app g (retract aConstructor n)) (idSec n) ≤ app aConstructor f
    rw [← h _ _ (widthPair_exact n)]
    exact (aConstructor_head_le_iff_widthPair f [] _).mp le_rfl n

/-- Admissible pairs are closed under widening with `a := A`:
`A r s. f r+ s+ ⊑ A f`, where `r+ = λu. r (u TOP) K ⊔ A r' s'. r (u (s' ⊥)) (K r')`
and `s+ = λx y. s ⟨x, y⟩`. Stated for any `g` that computes the widened callback. -/
theorem aConstructor_widen_le (f g : Behavior)
    (hg : ∀ r s, app (app g r) s = app (app f
      (app (app (Algebra.denote ASimple.retractStepTerm) aConstructor) r))
      (app (Algebra.denote ASimple.sectionStep) s)) :
    app aConstructor g ≤ app aConstructor f := by
  have hA : Completion.embed aConstructor ≤ Completion.A := Completion.aConstructor_eq_A.le
  apply (aConstructor_head_le_iff g [] _).mpr
  intro r s h
  change app (app g r) s ≤ _
  rw [hg]
  exact (aConstructor_head_le_iff f [] (app aConstructor f)).mp le_rfl _ _
    (ASimple.widen_admissible hA h)

/-! ### The fixed-point specification -/

/-- `ASpec` with the admissible-pair clause replaced by the fixed-point
inclusion `⟨I, I⟩ ⊔ a (widen a) ⊑ a` (`ASimpleIdentity.operator_apply`).
None of the three clauses has a hypothesis. -/
def ASpecFix (a : Behavior) : Prop :=
  app a (Algebra.denote .b) ≤ Algebra.denote .identity ∧
  (∀ g f, app a (app (app (Algebra.denote .b)
      (app (Algebra.denote .b) g)) f) ≤ app g (app a f)) ∧
  app operator a ≤ a

theorem eq_aConstructor_of_aSpecFix {a : Behavior} (h : ASpecFix a) : a = aConstructor := by
  refine le_antisymm (le_aConstructor_of_comp_natural h.1 h.2.1) ?_
  rw [aConstructor_eq_fixed]
  exact fixed_le h.2.2

/-- The fixed-point specification is equivalent to the Horn specification. -/
theorem aSpecFix_iff (a : Behavior) : ASpecFix a ↔ ASpec a := by
  constructor
  · intro h
    rw [eq_aConstructor_of_aSpecFix h]
    exact aSpec_aConstructor
  · intro h
    rw [eq_aConstructor_of_aSpec h]
    refine ⟨aSpec_aConstructor.1, aSpec_aConstructor.2.1, ?_⟩
    rw [aConstructor_eq_fixed, ← fixed_unfold]

end Hstar.Observation.Behavior
