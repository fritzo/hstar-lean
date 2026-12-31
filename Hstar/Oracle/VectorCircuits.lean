module

public import Hstar.Oracle.VectorCapacity

/-! # Counting shared circuits even with arbitrary interpretations of their constants -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)

abbrev Wire (k d : ℕ) := Fin k ⊕ Fin d

/-- A table of pairs of child wires, and an output wire. Unused cells are allowed. -/
abbrev Net (k d : ℕ) := (Fin d → Wire k d × Wire k d) × Wire k d

variable {k d n : ℕ}

theorem count_networks (k d : ℕ) : Fintype.card (Net k d) = (k + d) ^ (2 * d + 1) := by
  simp only [Net, Wire, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
    pow_succ, pow_mul, pow_zero, one_mul]

theorem lower (eval : Net k d → Completion)
    (h : ∀ F : Vector Bool n → Vector Bool n, ∃ a, Executes (eval a) F)
    (lib : 2 * k ≤ 2 ^ n) : 2 ^ n ≤ 2 * d := by
  by_contra! few
  have i := capacity eval h
  rw [count_networks] at i
  have t := Nat.pow_lt_pow_left (show k + d < 2 ^ n by omega) (by omega : 2 * d + 1 ≠ 0)
  have m := Nat.pow_le_pow_right (by omega : 0 < 2 ^ n) (show 2 * d + 1 ≤ 2 ^ n by omega)
  exact (not_lt_of_ge i) (lt_of_lt_of_le t m)

theorem hard (eval : Net k d → Completion) (lib : 2 * k ≤ 2 ^ n) (few : 2 * d < 2 ^ n) :
    ∃ F : Vector Bool n → Vector Bool n, ∀ a, ¬ Executes (eval a) F := by
  by_contra! h
  exact (not_lt_of_ge (lower eval h lib)) few

end Hstar.Observation.Completion.ScottData.LeanVec
