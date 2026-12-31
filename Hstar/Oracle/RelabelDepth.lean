module

public import Hstar.Oracle.RelabelVector

/-! # A transient of depth d requires at least d plus one coordinates -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
open DataTerms (value value_app)

variable {n d : ℕ} {r : (Fin n → Completion) → Fin n → Completion}

def Chain (r : (Fin n → Completion) → Fin n → Completion) (d : ℕ) :=
  ∃ x : ℕ → Fin n → Completion, x 1 ≠ x 0 ∧ ∀ j ≤ d, r (x j) = x (j - 1)

private def walk (u : Fin n → Fin n) (i : Fin n) : ℕ → Fin n
  | 0 => i
  | j + 1 => u (walk u i j)

theorem minimum (h : Uniform r) (v : Chain r d) : d + 1 ≤ n := by
  obtain ⟨u,w⟩ := selection.mp h
  obtain ⟨x,k,e⟩ := v
  obtain ⟨i,p⟩ := Function.ne_iff.mp k
  have go (l j : ℕ) (a : j ≤ d) : x j (walk u i l) = x (j - l) i := by
    induction l generalizing j with
    | zero => rfl
    | succ l ih =>
      rw [walk,← w (x j),e j a,ih (j - 1) (by omega)]
      rw [show j - 1 - l = j - (l + 1) by omega]
  let f := fun j : Fin (d + 1) => walk u i j
  have sep (b c : Fin (d + 1)) (lt : b < c) : f b ≠ f c := by
    intro t
    have y := congrArg (x (b.val + 1)) t
    unfold f at y
    rw [go _ _ (by omega),go _ _ (by omega),show b.val + 1 - b.val = 1 by omega,
      show b.val + 1 - c.val = 0 by omega] at y
    exact p y
  have j : Function.Injective f := by
    intro b c l
    exact le_antisymm (le_of_not_gt fun t => sep c b t l.symm)
      (le_of_not_gt fun t => sep b c t l)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f j

theorem unbounded (h : Uniform r) (x : ℕ → Fin n → Completion)
    (e : ∀ j, r (x j) = x (j - 1)) : x 1 = x 0 := by
  by_contra p
  exact Nat.not_succ_le_self n (minimum h ⟨x,p,fun j _ => e j⟩)

end Hstar.Observation.Completion.Relabel
