module

import Hstar.Oracle.Callback

public import Hstar.Oracle.ObservationBounds

/-! # Eventual uniform bounds for countably many programmable covers -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local notation "BOT" => embed (⊥ : Behavior)
open DataTerms (value value_app)

namespace Cover

variable {A X : Set Completion} {r : Completion}

def through (p : ℕ → Completion) (n : ℕ) := ⨆ i : Fin (n + 1), p i.val

theorem increasing (p : ℕ → Completion) : Monotone (through p) := by
  intro n m j
  exact iSup_le fun i => le_iSup_of_le (⟨i.val,by omega⟩ : Fin (m + 1)) le_rfl

theorem through_live {p : ℕ → Completion} {n : ℕ} {x : Completion} :
    through p n •ₐ x ≠ BOT ↔ ∃ i ≤ n, p i •ₐ x ≠ BOT := by
  rw [through,iSup_app_left]
  constructor
  · intro h
    by_contra! z
    exact h (le_antisymm (iSup_le fun i => (z _ (by omega : i.val ≤ n)).le)
      (embed_bot_le _))
  rintro ⟨i,j,k⟩ e
  exact k (le_antisymm ((le_iSup (fun i : Fin (n + 1) => p i.val •ₐ x)
    ⟨i,by omega⟩).trans_eq e) (embed_bot_le _))

theorem response (h : BoundedIn A X) (p : ℕ → Completion)
    (all : ∀ x ∈ X, ∃ i, p i •ₐ x ≠ BOT) :
    ∃ n, ∀ x ∈ A, ∃ i ≤ n, p i •ₐ x ≠ BOT := by
  simp only [← through_live]
  apply h _ (increasing p)
  intro x i
  obtain ⟨j,k⟩ := all x i
  exact ⟨j,through_live.mpr ⟨j,le_rfl,k⟩⟩

theorem eventual (h : TraceTest.Observes X r) (p : ℕ → ℕ → Completion)
    (all : ∀ n, ∀ x ∈ X, ∃ j, p n j •ₐ x ≠ BOT) :
    ∃ b : ℕ → ℕ, ∀ x ∈ X, ∃ m, ∀ n ≥ m, ∃ j ≤ b n, p n j •ₐ x ≠ BOT := by
  obtain ⟨a,l,q⟩ := decompose h
  choose t k using fun i n => response (q i).2 (p n) (all n)
  refine ⟨fun n => (Finset.range (n + 1)).sup (fun i => t i n),?_⟩
  intro x j
  obtain ⟨i,v⟩ := l x j
  refine ⟨i,fun n z => ?_⟩
  obtain ⟨w,d,c⟩ := k i n x v
  exact ⟨w,d.trans (Finset.le_sup (f := fun i => t i n) (Finset.mem_range.mpr (by omega))),c⟩
end Cover

end Hstar.Observation.Completion.Relabel
