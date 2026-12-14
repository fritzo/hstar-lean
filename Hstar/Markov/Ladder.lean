module

public import Hstar.Markov.NonBacktracking

/-!
# Flat ladder round trips

Count one unit per matching. For each leg, number the sites from the
departure endpoint (zero) to the destination (n). A direction pointing
out of the interval costs a phase to reverse. Randomizing the matching
independently at each step gives a reflecting simple random walk.
-/

@[expose] public section

namespace Hstar.ParallelTempering

variable {n : ℕ}

/-- Site k, clamped to the ladder. -/
def site (n k : ℕ) : Fin (n + 1) := ⟨min k n, by omega⟩

/-- In the direction representation, a successful exchange preserves
direction because both the site parity and the matching parity flip. -/
def advance (x : Fin (n + 1) × Bool) : Fin (n + 1) × Bool :=
  if x.2 then (site n (x.1.val + 1), decide (x.1.val < n))
  else (site n (x.1.val - 1), decide (x.1.val = 0))

/-- Independent fair matching, including the idle choice at an endpoint. -/
noncomputable def randomPhase (n : ℕ) : OracleKernel (Fin (n + 1)) :=
  (OracleKernel.deterministic (fun i => site n (i.val + 1))).mix
    (.deterministic (fun i => site n (i.val - 1))) (1 / 2) (by norm_num) (by norm_num)

private theorem random_eq (i : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    ∑ j, (randomPhase n).step i j * f j =
      (f (site n (i.val + 1)) + f (site n (i.val - 1))) / 2 := by
  simp only [randomPhase, OracleKernel.mix, OracleKernel.deterministic, add_mul,
    mul_assoc, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem random_solution (n : ℕ) :
    (randomPhase n).IsHittingSolution {i | i.val = n}
      (fun i => (n : ℝ) * (n + 1) - (i.val : ℝ) * (i.val + 1)) := by
  constructor
  · intro i hi
    change i.val = n at hi
    simp [hi]
  · intro i hi
    change i.val ≠ n at hi
    rw [random_eq]
    simp only [site, min_eq_left (show i.val + 1 ≤ n by omega),
      min_eq_left (show i.val - 1 ≤ n by omega)]
    cases i.val <;> simp only [Nat.succ_sub_one, Nat.cast_succ, Nat.zero_sub,
      Nat.cast_zero] <;> ring

theorem alternating_solution (n : ℕ) :
    (OracleKernel.deterministic (@advance n)).IsHittingSolution {x | x.1.val = n}
      (fun x => if x.1.val = n then 0 else if x.2 then (n : ℝ) - x.1.val
        else (n : ℝ) + x.1.val + 1) := by
  constructor
  · intro x hx
    exact ite_eq_left hx
  · rintro ⟨i, d⟩ hi
    change i.val ≠ n at hi
    simp only [OracleKernel.deterministic, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_eq_right hi]
    cases d
    · by_cases e : i.val = 0
      · simp [advance, site, e, Ne.symm (show n ≠ 0 by omega), add_comm]
      · simp only [advance, Bool.false_eq_true, ↓reduceIte, site,
          min_eq_left (show i.val - 1 ≤ n by omega), ite_eq_right (show i.val - 1 ≠ n by omega),
          decide_eq_false e, Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]
        ring
    · simp only [advance, ↓reduceIte, site, min_eq_left (show i.val + 1 ≤ n by omega),
        decide_eq_true (show i.val < n by omega)]
      split
      · rename_i e
        have he : (i.val : ℝ) + 1 = n := by exact_mod_cast e
        linarith
      · push_cast
        ring

/-- With n gaps, start aligned at the bottom. At the far endpoint
the next matching is idle. Measure the return leg in reflected coordinates. -/
theorem flat_round_trip (hn : 0 < n)
    {A : Fin (n + 1) × Bool → ℝ} {H : Fin (n + 1) → ℝ}
    (ha : (OracleKernel.deterministic (@advance n)).IsHittingSolution
      {x | x.1.val = n} A)
    (hh : (randomPhase n).IsHittingSolution {i | i.val = n} H) :
    A (0, true) + A (0, false) = 2 * (n : ℝ) + 1 ∧
      H 0 + H 0 = 2 * (n : ℝ) * (n + 1) := by
  let a k d := A (site n k, d)
  let h k := H (site n k)
  have hz : site n 0 = 0 := Fin.ext (Nat.zero_min _)
  have last : (site n n).val = n := min_self _
  have aend : a n true = 0 := ha.1 _ last
  have hend : h n = 0 := hh.1 _ last
  have bounce : A (0, false) = 1 + A (0, true) := by
    simpa [OracleKernel.deterministic, advance, hz] using
      ha.2 (0, false) (show (0 : Fin (n + 1)).val ≠ n from hn.ne)
  have step (k : ℕ) (hk : k < n) : a k true = 1 + a (k + 1) true := by
    have e : (site n k).val = k := min_eq_left hk.le
    simpa [a, OracleKernel.deterministic, advance, e, hk] using
      ha.2 (site n k, true) (show (site n k).val ≠ n by omega)
  have fair (k : ℕ) (hk : k < n) : h k = 1 + (h (k + 1) + h (k - 1)) / 2 := by
    have e : (site n k).val = k := min_eq_left hk.le
    have eq := hh.2 (site n k) (show (site n k).val ≠ n by omega)
    rw [random_eq, e] at eq
    exact eq
  have forward (k : ℕ) (hk : k ≤ n) : a 0 true = k + a k true := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (by omega), step k hk, Nat.cast_succ]
      ring
  have diff (k : ℕ) (hk : k < n) : h k - h (k + 1) = 2 * ((k : ℝ) + 1) := by
    induction k with
    | zero =>
      have e := fair 0 hk
      simp only [Nat.zero_sub, Nat.cast_zero] at *
      linarith
    | succ k ih =>
      have e := fair (k + 1) hk
      rw [Nat.add_sub_cancel] at e
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  have random (k : ℕ) (hk : k ≤ n) : h 0 = (k : ℝ) * (k + 1) + h k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega), diff k hk]
  have f := forward n le_rfl
  have r := random n le_rfl
  rw [aend, show a 0 true = A (0, true) by simp [a, hz]] at f
  rw [hend, show h 0 = H 0 by simp [h, hz]] at r
  constructor <;> linarith

end Hstar.ParallelTempering
