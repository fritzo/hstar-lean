module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.OrbitObservers
import Hstar.Oracle.ObservationDiagonal

/-! # Observable dependent products require compact tails for program covers -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
open DataTerms (value value_app)

namespace Cover

def Compact (fibers : Set Completion) :=
  ∀ p : ℕ → Completion, (∀ y ∈ fibers, ∃ j, p j •ₐ y ≠ BOT) →
    ∃ b, ∀ y ∈ fibers, ∃ i ≤ b, p i •ₐ y ≠ BOT

/-- The coordinates need only be realized separately and jointly onto.
Their descriptions need not be uniformly constructible. -/
structure Product (X : Set Completion) (fibers : ℕ → Set Completion) (f : ℕ → Completion) : Prop where
  total : ∀ x ∈ X, ∀ n, f n •ₐ x ∈ fibers n
  full : ∀ y : ℕ → Completion, (∀ n, y n ∈ fibers n) → ∃ x ∈ X, ∀ n, f n •ₐ x = y n

variable {X : Set Completion} {r : Completion} {fibers : ℕ → Set Completion} {f : ℕ → Completion}

theorem compact_tail (h : TraceTest.Observes X r) (k : Product X fibers f) (ne : X.Nonempty) :
    ∃ m, ∀ n ≥ m, Compact (fibers n) := by
  classical
  have test (n : ℕ) : ∃ p : ℕ → Completion, (∀ y ∈ fibers n, ∃ j, p j •ₐ y ≠ BOT) ∧
      (¬ Compact (fibers n) → ∀ b, ∃ y ∈ fibers n, ∀ i ≤ b, p i •ₐ y = BOT) := by
    by_cases v : Compact (fibers n)
    · refine ⟨fun _ => K •ₐ TOP,fun y _ => ⟨0,?_⟩,fun j => (j v).elim⟩
      rw [k_apply]
      exact fun e => Behavior.bot_ne_top (embedding.injective e.symm)
    unfold Compact at v
    push Not at v
    obtain ⟨p,j,t⟩ := v
    exact ⟨p,j,fun _ => t⟩
  choose p a b using test
  obtain ⟨l,j⟩ := eventual h (fun n i => p n i ○ f n) (by
    intro n x t
    simp only [comp_apply]
    exact a n _ (k.total x t n))
  obtain ⟨x,v⟩ := ne
  have find (n : ℕ) : ∃ y ∈ fibers n, ¬ Compact (fibers n) → ∀ i ≤ l n, p n i •ₐ y = BOT := by
    by_cases z : Compact (fibers n)
    · exact ⟨_,k.total x v n,fun i => (i z).elim⟩
    obtain ⟨y,t,q⟩ := b n z (l n)
    exact ⟨y,t,fun _ => q⟩
  choose y s t using find
  obtain ⟨w,d,u⟩ := k.full y s
  obtain ⟨m,v⟩ := j w d
  refine ⟨m,fun n i => ?_⟩
  obtain ⟨a,z,g⟩ := v n i
  rw [comp_apply,u] at g
  exact Classical.byContradiction fun c => g (t n c a z)

theorem compact_power {Z : Set Completion} (h : TraceTest.Observes X r)
    (k : Product X (fun _ => Z) f) (ne : X.Nonempty) : Compact Z := by
  obtain ⟨m,t⟩ := compact_tail h k ne
  exact t m le_rfl

end Cover

end Hstar.Observation.Completion.Relabel
