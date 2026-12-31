module

public import Hstar.Oracle.StreamNames
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.OrbitObservers
import Hstar.Oracle.ObservationDiagonal

/-! # No observable domain can represent every sequence of independently readable unbounded choices -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "BOT" => embed (⊥ : Behavior)
open DataTerms (value value_app)

namespace Cover

variable {X : Set Completion} {r : Completion}

/-- Readings at each position may use unrelated tests and oracles. -/
def Reads (p : ℕ → ℕ → Completion) (x : Completion) (a : ℕ → ℕ) :=
  ∀ n i, p n i •ₐ x ≠ BOT ↔ i = a n

theorem bounded_readings (h : TraceTest.Observes X r) (p : ℕ → ℕ → Completion)
    (total : ∀ x ∈ X, ∃ a, Reads p x a) :
    ∃ b : ℕ → ℕ, ∀ x ∈ X, ∀ a, Reads p x a → ∃ m, ∀ n ≥ m, a n ≤ b n := by
  obtain ⟨b,k⟩ := eventual h p (by
    intro n x v
    obtain ⟨a,y⟩ := total x v
    exact ⟨a n,(y n _).mpr rfl⟩)
  refine ⟨b,fun x v a t => ?_⟩
  obtain ⟨m,q⟩ := k x v
  refine ⟨m,fun n j => ?_⟩
  obtain ⟨i,u,z⟩ := q n j
  rwa [show a n = i from ((t n i).mp z).symm]

theorem no_full (p : ℕ → ℕ → Completion)
    (total : ∀ x ∈ X, ∃ a, Reads p x a)
    (full : ∀ a, ∃ x ∈ X, Reads p x a) : ¬ TraceTest.Observes X r := by
  intro h
  obtain ⟨b,k⟩ := bounded_readings h p total
  obtain ⟨x,j,t⟩ := full (fun n => b n + 1)
  obtain ⟨m,q⟩ := k x j _ t
  exact Nat.not_succ_le_self _ (q m le_rfl)

open StreamOrder
theorem no_streams {letters : ℕ → Completion} (j : Separated letters)
    (dec : ℕ → Completion) (total : ∀ x ∈ X, ∃ a : ℕ → ℕ, ∀ n, dec n •ₐ x = letters (a n))
    (full : ∀ a : ℕ → ℕ, ∃ x ∈ X, ∀ n, dec n •ₐ x = letters (a n)) :
    ¬ TraceTest.Observes X r := by
  choose t v w using j
  let p := fun n i => t i ○ dec n
  have k (x : Completion) (a : ℕ → ℕ) (e : ∀ n, dec n •ₐ x = letters (a n)) :
      Reads p x a := by
    intro n i
    unfold p
    rw [comp_apply,e]
    constructor
    · exact fun m => Classical.byContradiction fun l => m (w i _ (Ne.symm l))
    rintro rfl
    rw [v]
    exact fun h => Plotkin.idB_ne_bot (embedding.injective h)
  exact no_full p (fun x i => (total x i).imp (k x)) fun a => by
    obtain ⟨x,vx,b⟩ := full a
    exact ⟨x,vx,k x a b⟩

end Cover

end Hstar.Observation.Completion.Relabel
