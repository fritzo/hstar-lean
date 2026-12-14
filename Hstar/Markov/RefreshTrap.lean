module

public import Hstar.Markov.RefreshCorridor

/-!
# Escape through a portal followed by a corridor

The two states before entry are neutral (false) and portal (true).
A refresh redraws either state, even at the portal. Local motion from the
portal enters the second chain. This is a one-way hitting experiment.
-/

@[expose] public noncomputable section

namespace Hstar.Refresh

variable {X : Type*} [Fintype X]

/-- The trap precedes an arbitrary finite chain with a specified entry point. -/
def prepend (K : OracleKernel X) (entry : X) (a r : ℝ)
    (ha : 0 < a) (hb : a ≤ 1) (hr : 0 < r) (hu : r < 1) :
    OracleKernel (Bool ⊕ X) := by
  classical
  let p : Bool ⊕ X → Bool ⊕ X → ℝ
    | .inl b, .inl false => (if b then 0 else 1 - r) + r * (1 - a)
    | .inl _, .inl true => r * a
    | .inl b, .inr j => if b ∧ entry = j then 1 - r else 0
    | .inr _, .inl _ => 0
    | .inr i, .inr j => K.step i j
  refine ⟨p, ?_, ?_⟩
  · have ht := sub_nonneg.mpr hb
    have hs := sub_nonneg.mpr hu.le
    rintro (b | i) ((_|_) | j) <;> simp only [p] <;>
      first | exact K.nonneg .. | split <;> positivity | positivity
  · rintro (b | i)
    · cases b <;> simp [Fintype.sum_sum_type, p] <;> ring
    · simp [Fintype.sum_sum_type, p, K.row_sum]

/-- Escape time from a neutral start. -/
def trap (a r : ℝ) := 1 / (a * r * (1 - r))

/-- Starting at the portal saves the wait for the first successful redraw. -/
def stagedTime (f : X → ℝ) (entry : X) (a r : ℝ) : Bool ⊕ X → ℝ
  | .inl b => (if b then r else 1) * trap a r + f entry
  | .inr i => f i

theorem staged_solution (K : OracleKernel X) (entry : X) {a r : ℝ}
    (ha : 0 < a) (hb : a ≤ 1) (hr : 0 < r) (hu : r < 1)
    {S : Set X} {f : X → ℝ} (hf : K.IsHittingSolution S f) :
    (prepend K entry a r ha hb hr hu).IsHittingSolution (Sum.inr '' S)
      (stagedTime f entry a r) := by
  classical
  constructor
  · rintro _ ⟨i, hi, rfl⟩
    exact hf.1 i hi
  rintro (b | i) hi
  · have hp : 0 < 1 - r := by linarith
    cases b <;>
      simp [Fintype.sum_sum_type, prepend, stagedTime, trap, ite_mul] <;>
      field_simp <;> ring
  · simpa [Fintype.sum_sum_type, prepend, stagedTime] using
      hf.2 i (fun he => hi ⟨i, he, rfl⟩)

theorem trap_minimum {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : r < 1) :
    trap a r - 4 / a = (2 * r - 1) ^ 2 / (a * r * (1 - r)) := by
  have hp : 0 < 1 - r := by linarith
  unfold trap
  field_simp
  ring

/-- Total hitting time from the neutral state. -/
def cost (n a r : ℝ) := trap a r + corridor n r

open ReversibleChain

/-- A single finite kernel realizes the sum of the two costs. -/
theorem total_time {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n)
    {a r : ℝ} (ha : 0 < a) (hb : a ≤ 1) (hr : 0 < r) (hu : r < 1) :
    let C := cycleChain (2 * n) (by omega)
    let e := cycleFwdEdge (2 * n) (by omega) ((n : ZMod (2 * n)) - 1)
    let K := C.nonBacktrackingRefreshKernel id Function.surjective_id r hr.le hu.le
    ∃! f, (prepend K e a r ha hb hr hu).IsHittingSolution
      (Sum.inr '' {z | z.val.2 = 0}) f ∧ f (.inl false) = cost n a r := by
  intro C e K
  have hs := staged_solution K e ha hb hr hu
    (cycle_solution (N := 2 * n) (by omega) hr.le hu)
  refine ⟨_, ⟨hs, ?_⟩, fun _ hg => hg.1.unique hs⟩
  have he : e.val.2 = n := sub_add_cancel _ _
  simp only [stagedTime, Bool.false_eq_true, ↓reduceIte, one_mul, cost]
  exact congrArg (trap a r + ·) (midpoint hn hu e he)

end Hstar.Refresh
