module

public import Hstar.ForMathlib.Closure

/-!
# Reversing the closure recursion changes its meaning

A Scott-continuous map on a powerset lattice distinguishes
μg. id ⊔ f ∘ g from μg. id ⊔ g ∘ f. The map emits b when it sees a,
and emits c only when it sees both a and b.

This is an order-theoretic counterexample, not a claimed SKJ interpretation.
-/

@[expose] public section

namespace Hstar.ClosureCounterexample

inductive Atom where
  | a | b | c
  deriving DecidableEq

open Atom

/-- A monotone map whose two-input observation detects accumulated information. -/
def trigger : Set Atom →o Set Atom where
  toFun X := {p | (p = b ∧ a ∈ X) ∨ (p = c ∧ a ∈ X ∧ b ∈ X)}
  monotone' _ _ h _ hp := by
    rcases hp with ⟨rfl, ha⟩ | ⟨rfl, ha, hb⟩
    · exact Or.inl ⟨rfl, h ha⟩
    · exact Or.inr ⟨rfl, h ha, h hb⟩

@[simp] theorem mem_trigger (p : Atom) (X : Set Atom) :
    p ∈ trigger X ↔ (p = b ∧ a ∈ X) ∨ (p = c ∧ a ∈ X ∧ b ∈ X) := Iff.rfl

theorem trigger_twice (X : Set Atom) : trigger (trigger X) = ∅ := by
  ext p
  simp

/-- Directed joins can supply both inputs even when they come from different members. -/
theorem trigger_sUnion {d : Set (Set Atom)} (hd : DirectedOn (· ≤ ·) d) :
    trigger (⋃₀ d) = ⋃₀ (trigger '' d) := by
  apply Set.Subset.antisymm
  · intro p hp
    rcases hp with ⟨rfl, X, hX, ha⟩ | ⟨rfl, ⟨X, hX, ha⟩, ⟨Y, hY, hb⟩⟩
    · exact ⟨trigger X, ⟨X, hX, rfl⟩, Or.inl ⟨rfl, ha⟩⟩
    · obtain ⟨Z, hZ, hXZ, hYZ⟩ := hd X hX Y hY
      exact ⟨trigger Z, ⟨Z, hZ, rfl⟩, Or.inr ⟨rfl, hXZ ha, hYZ hb⟩⟩
  · rintro p ⟨_, ⟨X, hX, rfl⟩, hp⟩
    exact trigger.mono (Set.subset_sUnion_of_mem hX) hp

theorem trigger_continuous : ScottContinuous trigger := by
  intro d _ hd X hX
  have h : X = ⋃₀ d := hX.sSup_eq.symm
  subst X
  rw [trigger_sUnion hd]
  exact isLUB_sSup _

/-- The tempting, reversed function-space recursion. -/
def reverseStep {D : Type*} [CompleteLattice D] (f : D →o D) :
    (D →o D) →o (D →o D) where
  toFun g := OrderHom.id ⊔ g.comp f
  monotone' _ _ h := sup_le_sup le_rfl (fun x => h (f x))

/-- Here the reversed recursion accumulates only X and f(X). -/
theorem reverse_lfp :
    (reverseStep trigger).lfp = OrderHom.id ⊔ trigger := by
  apply le_antisymm
  · apply (reverseStep trigger).lfp_le
    intro X
    change X ∪ (trigger X ∪ trigger (trigger X)) ⊆ X ∪ trigger X
    rw [trigger_twice, Set.union_empty]
  · intro X
    have h (Y : Set Atom) :
        Y ∪ (reverseStep trigger).lfp (trigger Y) ≤ (reverseStep trigger).lfp Y :=
      (congrArg (fun g : Set Atom →o Set Atom => g Y) (reverseStep trigger).map_lfp).le
    exact sup_le (le_sup_left.trans (h X))
      ((le_sup_left.trans (h (trigger X))).trans (le_sup_right.trans (h X)))

/-- Correct saturation observes c after accumulating both a and b. -/
theorem c_mem_saturate : c ∈ Closure.saturate trigger {a} := by
  have ha : a ∈ Closure.saturate trigger {a} := Closure.le_saturate trigger {a} rfl
  have hb : b ∈ Closure.saturate trigger {a} :=
    Closure.le_generated trigger {a} (Or.inl ⟨rfl, rfl⟩)
  exact Closure.map_saturate_le trigger {a} (Or.inr ⟨rfl, ha, hb⟩)

/-- The reversed recursion misses c. -/
theorem c_notMem_reverse : c ∉ (reverseStep trigger).lfp {a} := by
  rw [reverse_lfp]
  simp

/-- Even Scott continuity does not justify reversing the closure recursion. -/
theorem continuous_counterexample :
    ScottContinuous trigger ∧ Closure.universal trigger ≠ (reverseStep trigger).lfp := by
  refine ⟨trigger_continuous, ?_⟩
  intro h
  have hc : c ∈ Closure.universal trigger {a} := c_mem_saturate
  rw [h] at hc
  exact c_notMem_reverse hc

end Hstar.ClosureCounterexample
