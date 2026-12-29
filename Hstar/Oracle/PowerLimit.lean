module

public import Hstar.Oracle.DiscreteComprehension
import Hstar.Oracle.Profile

/-! # Limits on iterating the power set

A domain supporting all relative zero sets is countable. Even with an
arbitrary membership relation, a completed value cannot name every family
of subsets of the natural numbers.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion

/-- One finite isolating test per point gives an injection into the natural numbers. -/
theorem Isolated.countable {D : Completion → Prop} (h : Isolated D) :
    Countable {x // D x} := by
  have witness (x : {x // D x}) :
      ∃ n, ∀ y, D y → (app (embed (Profile.val n)) y = embed (⊥ : Behavior) ↔ y ≠ x.val) := by
    obtain ⟨p, hp⟩ := h x x.property
    obtain ⟨n, rfl⟩ := Profile.onto p
    exact ⟨n, hp⟩
  choose f hf using witness
  refine Function.Injective.countable (f := f) ?_
  intro x y eq
  apply Subtype.ext
  by_contra ne
  have z := (hf y x x.property).mpr ne
  rw [← eq] at z
  exact (hf x x x.property).mp z rfl

theorem HasKernels.countable {D : Completion → Prop} (h : HasKernels D) :
    Countable {x // D x} := (hasKernels_iff.mp h).countable

/-- The obstruction even allows many names per set and a completely
external decoding operation on the carrier. -/
theorem no_kernels_for_sets {D : Completion → Prop}
    (read : {x // D x} → Set ℕ) (onto : Function.Surjective read) : ¬ HasKernels D := by
  intro h
  obtain ⟨f, hf⟩ := h.countable.exists_injective_nat
  exact Function.cantor_injective _ (hf.comp (Function.injective_surjInv onto))

/-- Diagonalization against arbitrary readings of completed names. No
restriction on how membership is interpreted or how names are identified. -/
theorem no_second_power (read : Completion → Set (Set ℕ)) :
    ¬ Function.Surjective read :=
  Function.cantor_surjective _ ∘ (fun h => Function.Surjective.comp h Profile.realize_onto)

end Hstar.Observation.Completion
