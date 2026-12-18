module

public import Hstar.Diffusion.Quadratic.Upper
import Hstar.Diffusion.Quadratic.Mass

/-!
# Multi-class fiber-collapse and spectral-radius entropy bounds

For any algebra `M`, any finite partition `cls : X → ι`, and any per-step
fiber-mass lower bound that keeps a subset of the two argument surprisals
(`keepL`, `keepR`), the vector of class partial entropies satisfies a finite
nonnegative linear recurrence `h(n+1) ≤ c + D h(n)`.

Whenever `D` admits a positive sub-invariant weight vector `w > 0` with
`∑ i, w i * D i j ≤ r * w j` for some `r < 1` (the Collatz-Wielandt certificate
for spectral radius `< 1`), finite-time Shannon entropy is uniformly bounded.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X ι : Type}

open Classical in
/-- Partial Shannon entropy contributed by elements in class `i`. -/
def partEntropy (cls : X → ι) (u : Law X) (i : ι) : ℝ :=
  u.expect fun x => if cls x = i then -Real.log (u.mass x) else 0

theorem partEntropy_nonneg (cls : X → ι) (u : Law X) (i : ι) :
    0 ≤ partEntropy cls u i := by
  classical
  unfold partEntropy
  calc
    (0 : ℝ) = u.expect (fun _ => 0) := (u.expect_const 0).symm
    _ ≤ _ := u.mono fun x => by
      split
      · exact neg_nonneg.mpr (Real.log_nonpos (u.mass_nonneg x) (u.mass_le_one x))
      · exact le_rfl

theorem sum_partEntropy [Fintype ι] (cls : X → ι) (u : Law X) :
    ∑ i : ι, partEntropy cls u i = entropy u := by
  classical
  obtain ⟨s, hs⟩ := u.finite_sum
  unfold partEntropy entropy
  simp_rw [hs s (Finset.Subset.refl s)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← Finset.mul_sum]
  congr 1
  simp

open Classical in
/-- One-step fiber-collapse inequality for a single law `u`: on each positive-mass
production `(b, x, y)`, the output surprisal is bounded by the production surprisal
plus a uniform `slack` and whichever of `-log u(x)`, `-log u(y)` are kept. -/
structure FiberStep (G : Grammar A B) (M : Algebra A B X) (u : Law X) where
  keepL : B → X → X → Prop
  keepR : B → X → X → Prop
  slack : ℝ
  slack_nonneg : 0 ≤ slack
  bound : ∀ b x y, 0 < G.operations.mass b → 0 < u.mass x → 0 < u.mass y →
    -Real.log ((step G M u).mass (M.op b x y)) ≤
      (-Real.log G.p + -Real.log (G.operations.mass b)) + slack +
      (if keepL b x y then -Real.log (u.mass x) else 0) +
      (if keepR b x y then -Real.log (u.mass y) else 0)

open Classical in
theorem partEntropy_step_le [Fintype ι] (G : Grammar A B) (M : Algebra A B X)
    (cls : X → ι) (u : Law X) (hp : 0 < G.p) (hl : G.p < 1)
    (F : FiberStep G M u) (DL DR : ι → ι → ℝ)
    (hL : ∀ i j x, cls x = j →
      G.p * G.operations.expect (fun b => u.expect fun y =>
        if cls (M.op b x y) = i ∧ F.keepL b x y then 1 else 0) ≤ DL i j)
    (hR : ∀ i j y, cls y = j →
      G.p * G.operations.expect (fun b => u.expect fun x =>
        if cls (M.op b x y) = i ∧ F.keepR b x y then 1 else 0) ≤ DR i j)
    (i : ι) :
    partEntropy cls (step G M u) i ≤
      (productionEntropy G + G.p * F.slack) +
        ∑ j : ι, (DL i j + DR i j) * partEntropy cls u j := by
  classical
  have ha := sub_pos.mpr hl
  have hlog_nonneg : ∀ x, 0 ≤ -Real.log (u.mass x) := fun x =>
    neg_nonneg.mpr (Real.log_nonpos (u.mass_nonneg x) (u.mass_le_one x))
  have hgen_nonneg : ∀ a, 0 < G.generators.mass a →
      0 ≤ -Real.log (1 - G.p) + -Real.log (G.generators.mass a) := fun a _ =>
    add_nonneg (neg_nonneg.mpr (Real.log_nonpos ha.le (by linarith [G.valid.1])))
      (neg_nonneg.mpr (Real.log_nonpos (G.generators.mass_nonneg a) (G.generators.mass_le_one a)))
  have hop_nonneg : ∀ b, 0 < G.operations.mass b →
      0 ≤ (-Real.log G.p + -Real.log (G.operations.mass b)) + F.slack := fun b _ =>
    add_nonneg
      (add_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le G.valid.2))
        (neg_nonneg.mpr (Real.log_nonpos (G.operations.mass_nonneg b) (G.operations.mass_le_one b))))
      F.slack_nonneg
  have h1 : partEntropy cls (step G M u) i ≤
      (1 - G.p) * G.generators.expect (fun a =>
        -Real.log (1 - G.p) + -Real.log (G.generators.mass a)) +
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        ((-Real.log G.p + -Real.log (G.operations.mass b)) + F.slack) +
        ((if cls (M.op b x y) = i ∧ F.keepL b x y then (1 : ℝ) else 0) * -Real.log (u.mass x) +
         (if cls (M.op b x y) = i ∧ F.keepR b x y then (1 : ℝ) else 0) * -Real.log (u.mass y))) := by
    unfold partEntropy
    rw [expect_step]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ ha.le
      apply Law.mono_pos
      intro a hma
      split
      · have hh := Real.log_le_log (mul_pos ha hma) (mass_gen_le G M u a)
        rw [Real.log_mul ha.ne' hma.ne'] at hh
        linarith
      · exact hgen_nonneg a hma
    · apply mul_le_mul_of_nonneg_left _ hp.le
      apply Law.mono_pos; intro b hb
      apply Law.mono_pos; intro x hx
      apply Law.mono_pos; intro y hy
      by_cases hci : cls (M.op b x y) = i
      · simp only [hci, true_and, ↓reduceIte]
        have hfb := F.bound b x y hb hx hy
        by_cases hl' : F.keepL b x y <;> by_cases hr' : F.keepR b x y <;>
          simp only [hl', hr', ↓reduceIte, one_mul, zero_mul] at hfb ⊢ <;> linarith
      · simp only [hci, false_and, ↓reduceIte, zero_mul, add_zero]
        exact hop_nonneg b hb
  have hexpand :
      (1 - G.p) * G.generators.expect (fun a =>
        -Real.log (1 - G.p) + -Real.log (G.generators.mass a)) +
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        ((-Real.log G.p + -Real.log (G.operations.mass b)) + F.slack) +
        ((if cls (M.op b x y) = i ∧ F.keepL b x y then (1 : ℝ) else 0) * -Real.log (u.mass x) +
         (if cls (M.op b x y) = i ∧ F.keepR b x y then (1 : ℝ) else 0) * -Real.log (u.mass y))) =
      (productionEntropy G + G.p * F.slack) +
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        (if cls (M.op b x y) = i ∧ F.keepL b x y then (1 : ℝ) else 0) * -Real.log (u.mass x)) +
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        (if cls (M.op b x y) = i ∧ F.keepR b x y then (1 : ℝ) else 0) * -Real.log (u.mass y)) := by
    simp only [Law.expect_add, Law.expect_const, productionEntropy, entropy]
    ring
  have hL_term :
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        (if cls (M.op b x y) = i ∧ F.keepL b x y then (1 : ℝ) else 0) * -Real.log (u.mass x)) ≤
      ∑ j : ι, DL i j * partEntropy cls u j := by
    obtain ⟨sb, hsb⟩ := G.operations.finite_sum
    obtain ⟨sx, hsx⟩ := u.finite_sum
    have hsw :
        G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
          (if cls (M.op b x y) = i ∧ F.keepL b x y then (1 : ℝ) else 0) * -Real.log (u.mass x)) =
        ∑ x ∈ sx, u.mass x * (-Real.log (u.mass x)) *
          (G.p * G.operations.expect (fun b => u.expect fun y =>
            if cls (M.op b x y) = i ∧ F.keepL b x y then 1 else 0)) := by
      simp_rw [hsb sb (by rfl), hsx sx (by rfl)]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hsw]
    have hle : (∑ x ∈ sx, u.mass x * (-Real.log (u.mass x)) *
          (G.p * G.operations.expect (fun b => u.expect fun y =>
            if cls (M.op b x y) = i ∧ F.keepL b x y then 1 else 0))) ≤
        ∑ x ∈ sx, u.mass x * (-Real.log (u.mass x)) * DL i (cls x) :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hL i (cls x) x rfl)
          (mul_nonneg (u.mass_nonneg x) (hlog_nonneg x))
    refine hle.trans_eq ?_
    have hrhs : (∑ j : ι, DL i j * partEntropy cls u j) =
        ∑ x ∈ sx, u.mass x * (-Real.log (u.mass x)) * DL i (cls x) := by
      unfold partEntropy
      simp_rw [hsx sx (by rfl), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (cls x)]
      · simp; ring
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    exact hrhs.symm
  have hR_term :
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        (if cls (M.op b x y) = i ∧ F.keepR b x y then (1 : ℝ) else 0) * -Real.log (u.mass y)) ≤
      ∑ j : ι, DR i j * partEntropy cls u j := by
    obtain ⟨sb, hsb⟩ := G.operations.finite_sum
    obtain ⟨sx, hsx⟩ := u.finite_sum
    have hsw :
        G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
          (if cls (M.op b x y) = i ∧ F.keepR b x y then (1 : ℝ) else 0) * -Real.log (u.mass y)) =
        ∑ y ∈ sx, u.mass y * (-Real.log (u.mass y)) *
          (G.p * G.operations.expect (fun b => u.expect fun x =>
            if cls (M.op b x y) = i ∧ F.keepR b x y then 1 else 0)) := by
      simp_rw [hsb sb (by rfl), hsx sx (by rfl)]
      simp only [Finset.mul_sum]
      trans ∑ b ∈ sb, ∑ y ∈ sx, ∑ x ∈ sx,
          G.p * (G.operations.mass b * (u.mass x * (u.mass y *
            ((if cls (M.op b x y) = i ∧ F.keepR b x y then (1 : ℝ) else 0) *
              -Real.log (u.mass y)))))
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hsw]
    have hle : (∑ y ∈ sx, u.mass y * (-Real.log (u.mass y)) *
          (G.p * G.operations.expect (fun b => u.expect fun x =>
            if cls (M.op b x y) = i ∧ F.keepR b x y then 1 else 0))) ≤
        ∑ y ∈ sx, u.mass y * (-Real.log (u.mass y)) * DR i (cls y) :=
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hR i (cls y) y rfl)
          (mul_nonneg (u.mass_nonneg y) (hlog_nonneg y))
    refine hle.trans_eq ?_
    have hrhs : (∑ j : ι, DR i j * partEntropy cls u j) =
        ∑ y ∈ sx, u.mass y * (-Real.log (u.mass y)) * DR i (cls y) := by
      unfold partEntropy
      simp_rw [hsx sx (by rfl), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (cls y)]
      · simp; ring
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    exact hrhs.symm
  have hsum_add : (∑ j : ι, DL i j * partEntropy cls u j) +
      (∑ j : ι, DR i j * partEntropy cls u j) =
      ∑ j : ι, (DL i j + DR i j) * partEntropy cls u j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Spectral-radius subcriticality criterion via a positive left sub-eigenvector:
if `h(n+1) ≤ c + D h(n)` eventually and `∃ w > 0, r < 1` with `∑ i, w i * D i j ≤ r * w j`,
then finite-time Shannon entropy is uniformly bounded on `M`. -/
theorem boundedEntropy_of_matrix [Fintype ι] [Nonempty ι]
    (G : Grammar A B) (M : Algebra A B X) (cls : X → ι)
    (D : ι → ι → ℝ) (c : ι → ℝ) (N : ℕ)
    (hstep : ∀ n ≥ N, ∀ i : ι,
      partEntropy cls (evolve G M (n + 1)) i ≤
        c i + ∑ j : ι, D i j * partEntropy cls (evolve G M n) j)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hspec : ∀ j : ι, ∑ i : ι, w i * D i j ≤ r * w j) :
    BoundedEntropy G M := by
  let W : ℕ → ℝ := fun n => ∑ i : ι, w i * partEntropy cls (evolve G M n) i
  let Cw : ℝ := ∑ i : ι, w i * c i
  have hW_step : ∀ n ≥ N, W (n + 1) ≤ Cw + r * W n := by
    intro n hn
    dsimp only [W, Cw]
    calc
      ∑ i : ι, w i * partEntropy cls (evolve G M (n + 1)) i
          ≤ ∑ i : ι, w i * (c i + ∑ j : ι, D i j * partEntropy cls (evolve G M n) j) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstep n hn i) (hw i).le
      _ = (∑ i : ι, w i * c i) +
            ∑ j : ι, (∑ i : ι, w i * D i j) * partEntropy cls (evolve G M n) j := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (∑ i : ι, w i * c i) +
            ∑ j : ι, (r * w j) * partEntropy cls (evolve G M n) j := by
        apply add_le_add le_rfl
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hspec j) (partEntropy_nonneg cls _ j)
      _ = (∑ i : ι, w i * c i) + r * ∑ j : ι, w j * partEntropy cls (evolve G M n) j := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  let B0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ W
  let Bw : ℝ := max B0 (Cw / (1 - r))
  have hBw_inv : Cw ≤ Bw * (1 - r) :=
    (div_le_iff₀ (sub_pos.mpr hr1)).mp (le_max_right _ _)
  have hW_ge : ∀ k, W (N + k) ≤ Bw := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact (Finset.le_sup' W (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans (le_max_left _ _)
    | succ k ih =>
      rw [← Nat.add_assoc]
      have hs := hW_step (N + k) (Nat.le_add_right N k)
      linarith [mul_le_mul_of_nonneg_left ih hr0]
  have hW_all : ∀ n, W n ≤ Bw := by
    intro n
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' W (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
      exact hW_ge k
  obtain ⟨i0⟩ := ‹Nonempty ι›
  let wmin : ℝ := Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩ w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff _).mpr fun i _ => hw i
  refine ⟨Bw / wmin, fun n => ?_⟩
  rw [le_div_iff₀ hwmin_pos, ← sum_partEntropy cls (evolve G M n), Finset.sum_mul]
  calc
    ∑ i : ι, partEntropy cls (evolve G M n) i * wmin
        ≤ ∑ i : ι, w i * partEntropy cls (evolve G M n) i :=
      Finset.sum_le_sum fun i _ => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Finset.inf'_le w (Finset.mem_univ i)) (partEntropy_nonneg cls _ i)
    _ ≤ Bw := hW_all n

/-- Weighted Shannon entropy `∑ i, w i * partEntropy cls u i` as a single expectation. -/
def weightedEntropy (cls : X → ι) (w : ι → ℝ) (u : Law X) : ℝ :=
  u.expect fun x => w (cls x) * -Real.log (u.mass x)

theorem weightedEntropy_eq_sum [Fintype ι] (cls : X → ι) (w : ι → ℝ) (u : Law X) :
    weightedEntropy cls w u = ∑ i : ι, w i * partEntropy cls u i := by
  classical
  obtain ⟨s, hs⟩ := u.finite_sum
  unfold weightedEntropy partEntropy
  simp_rw [hs s (Finset.Subset.refl s), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (cls x)]
  · simp; ring
  · intro i _ hi; simp [Ne.symm hi]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

open Classical in
/-- Non-double-counting weighted entropy step bound: each production `(b, x, y)` lands
in a single output class `cls (M.op b x y)`, so its weight `w (cls (M.op b x y))` is
counted once rather than summed over all reachable classes. -/
theorem weightedEntropy_step_le [Fintype ι] [Nonempty ι]
    (G : Grammar A B) (M : Algebra A B X) (cls : X → ι) (u : Law X)
    (hp : 0 < G.p) (hl : G.p < 1)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (F : FiberStep G M u) (RL RR : ι → ℝ)
    (hL : ∀ j x, cls x = j →
      G.p * G.operations.expect (fun b => u.expect fun y =>
        if F.keepL b x y then w (cls (M.op b x y)) else 0) ≤ RL j)
    (hR : ∀ j y, cls y = j →
      G.p * G.operations.expect (fun b => u.expect fun x =>
        if F.keepR b x y then w (cls (M.op b x y)) else 0) ≤ RR j) :
    weightedEntropy cls w (step G M u) ≤
      (Finset.univ.sup' Finset.univ_nonempty w) * (productionEntropy G + G.p * F.slack) +
        ∑ j : ι, (RL j + RR j) * partEntropy cls u j := by
  let wmax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hwmax_ge : ∀ i, w i ≤ wmax := fun i => Finset.le_sup' w (Finset.mem_univ i)
  have ha := sub_pos.mpr hl
  have hlog_nonneg : ∀ x, 0 ≤ -Real.log (u.mass x) := fun x =>
    neg_nonneg.mpr (Real.log_nonpos (u.mass_nonneg x) (u.mass_le_one x))
  have hgen_nonneg : ∀ a, 0 < G.generators.mass a →
      0 ≤ -Real.log (1 - G.p) + -Real.log (G.generators.mass a) := fun a _ =>
    add_nonneg (neg_nonneg.mpr (Real.log_nonpos ha.le (by linarith [G.valid.1])))
      (neg_nonneg.mpr (Real.log_nonpos (G.generators.mass_nonneg a) (G.generators.mass_le_one a)))
  have hop_nonneg : ∀ b, 0 < G.operations.mass b →
      0 ≤ (-Real.log G.p + -Real.log (G.operations.mass b)) + F.slack := fun b _ =>
    add_nonneg
      (add_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le G.valid.2))
        (neg_nonneg.mpr (Real.log_nonpos (G.operations.mass_nonneg b) (G.operations.mass_le_one b))))
      F.slack_nonneg
  have h1 : weightedEntropy cls w (step G M u) ≤
      (1 - G.p) * G.generators.expect (fun a =>
        wmax * (-Real.log (1 - G.p) + -Real.log (G.generators.mass a))) +
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        wmax * ((-Real.log G.p + -Real.log (G.operations.mass b)) + F.slack) +
        ((if F.keepL b x y then w (cls (M.op b x y)) else 0) * -Real.log (u.mass x) +
         (if F.keepR b x y then w (cls (M.op b x y)) else 0) * -Real.log (u.mass y))) := by
    unfold weightedEntropy
    rw [expect_step]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ ha.le
      apply Law.mono_pos
      intro a hma
      have hh := Real.log_le_log (mul_pos ha hma) (mass_gen_le G M u a)
      rw [Real.log_mul ha.ne' hma.ne'] at hh
      have hle : -Real.log ((step G M u).mass (M.gen a)) ≤
          -Real.log (1 - G.p) + -Real.log (G.generators.mass a) := by linarith
      exact (mul_le_mul_of_nonneg_left hle (hw _).le).trans
        (mul_le_mul_of_nonneg_right (hwmax_ge _) (hgen_nonneg a hma))
    · apply mul_le_mul_of_nonneg_left _ hp.le
      apply Law.mono_pos; intro b hb
      apply Law.mono_pos; intro x hx
      apply Law.mono_pos; intro y hy
      have hfb := F.bound b x y hb hx hy
      have hmul := mul_le_mul_of_nonneg_left hfb (hw (cls (M.op b x y))).le
      have hprod : w (cls (M.op b x y)) *
            ((-Real.log G.p + -Real.log (G.operations.mass b)) + F.slack) ≤
          wmax * ((-Real.log G.p + -Real.log (G.operations.mass b)) + F.slack) :=
        mul_le_mul_of_nonneg_right (hwmax_ge _) (hop_nonneg b hb)
      by_cases hl' : F.keepL b x y <;> by_cases hr' : F.keepR b x y <;>
        simp only [hl', hr', ↓reduceIte, zero_mul] at hmul ⊢ <;> linarith
  have hexpect_mul_left : ∀ {Y : Type} (v : Law Y) (c : ℝ) (f : Y → ℝ),
      v.expect (fun y => c * f y) = c * v.expect f := by
    intro Y v c f
    obtain ⟨s, hs⟩ := v.finite_sum
    simp only [hs s (Finset.Subset.refl s), Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hexpand :
      (1 - G.p) * G.generators.expect (fun a =>
        wmax * (-Real.log (1 - G.p) + -Real.log (G.generators.mass a))) +
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        wmax * ((-Real.log G.p + -Real.log (G.operations.mass b)) + F.slack) +
        ((if F.keepL b x y then w (cls (M.op b x y)) else 0) * -Real.log (u.mass x) +
         (if F.keepR b x y then w (cls (M.op b x y)) else 0) * -Real.log (u.mass y))) =
      wmax * (productionEntropy G + G.p * F.slack) +
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        (if F.keepL b x y then w (cls (M.op b x y)) else 0) * -Real.log (u.mass x)) +
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        (if F.keepR b x y then w (cls (M.op b x y)) else 0) * -Real.log (u.mass y)) := by
    simp only [Law.expect_add, Law.expect_const, hexpect_mul_left, productionEntropy, entropy]
    ring
  have hL_term :
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        (if F.keepL b x y then w (cls (M.op b x y)) else 0) * -Real.log (u.mass x)) ≤
      ∑ j : ι, RL j * partEntropy cls u j := by
    obtain ⟨sb, hsb⟩ := G.operations.finite_sum
    obtain ⟨sx, hsx⟩ := u.finite_sum
    have hsw :
        G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
          (if F.keepL b x y then w (cls (M.op b x y)) else 0) * -Real.log (u.mass x)) =
        ∑ x ∈ sx, u.mass x * (-Real.log (u.mass x)) *
          (G.p * G.operations.expect (fun b => u.expect fun y =>
            if F.keepL b x y then w (cls (M.op b x y)) else 0)) := by
      simp_rw [hsb sb (Finset.Subset.refl sb), hsx sx (Finset.Subset.refl sx)]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun y _ => by ring
    rw [hsw]
    have hle : (∑ x ∈ sx, u.mass x * (-Real.log (u.mass x)) *
          (G.p * G.operations.expect (fun b => u.expect fun y =>
            if F.keepL b x y then w (cls (M.op b x y)) else 0))) ≤
        ∑ x ∈ sx, u.mass x * (-Real.log (u.mass x)) * RL (cls x) :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hL (cls x) x rfl)
          (mul_nonneg (u.mass_nonneg x) (hlog_nonneg x))
    refine hle.trans_eq ?_
    have hrhs : (∑ j : ι, RL j * partEntropy cls u j) =
        ∑ x ∈ sx, u.mass x * (-Real.log (u.mass x)) * RL (cls x) := by
      unfold partEntropy
      simp_rw [hsx sx (Finset.Subset.refl sx), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (cls x)]
      · simp; ring
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    exact hrhs.symm
  have hR_term :
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        (if F.keepR b x y then w (cls (M.op b x y)) else 0) * -Real.log (u.mass y)) ≤
      ∑ j : ι, RR j * partEntropy cls u j := by
    obtain ⟨sb, hsb⟩ := G.operations.finite_sum
    obtain ⟨sx, hsx⟩ := u.finite_sum
    have hsw :
        G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
          (if F.keepR b x y then w (cls (M.op b x y)) else 0) * -Real.log (u.mass y)) =
        ∑ y ∈ sx, u.mass y * (-Real.log (u.mass y)) *
          (G.p * G.operations.expect (fun b => u.expect fun x =>
            if F.keepR b x y then w (cls (M.op b x y)) else 0)) := by
      simp_rw [hsb sb (Finset.Subset.refl sb), hsx sx (Finset.Subset.refl sx)]
      simp only [Finset.mul_sum]
      trans ∑ b ∈ sb, ∑ y ∈ sx, ∑ x ∈ sx,
          G.p * (G.operations.mass b * (u.mass x * (u.mass y *
            ((if F.keepR b x y then w (cls (M.op b x y)) else 0) *
              -Real.log (u.mass y)))))
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun x _ => by ring
    rw [hsw]
    have hle : (∑ y ∈ sx, u.mass y * (-Real.log (u.mass y)) *
          (G.p * G.operations.expect (fun b => u.expect fun x =>
            if F.keepR b x y then w (cls (M.op b x y)) else 0))) ≤
        ∑ y ∈ sx, u.mass y * (-Real.log (u.mass y)) * RR (cls y) :=
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hR (cls y) y rfl)
          (mul_nonneg (u.mass_nonneg y) (hlog_nonneg y))
    refine hle.trans_eq ?_
    have hrhs : (∑ j : ι, RR j * partEntropy cls u j) =
        ∑ y ∈ sx, u.mass y * (-Real.log (u.mass y)) * RR (cls y) := by
      unfold partEntropy
      simp_rw [hsx sx (Finset.Subset.refl sx), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (cls y)]
      · simp; ring
      · intro j _ hj; simp [Ne.symm hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    exact hrhs.symm
  have hsum_add : (∑ j : ι, RL j * partEntropy cls u j) +
      (∑ j : ι, RR j * partEntropy cls u j) =
      ∑ j : ι, (RL j + RR j) * partEntropy cls u j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Uniform entropy bound from an eventual scalar contraction on weighted entropy. -/
theorem boundedEntropy_of_weighted [Finite ι] [Nonempty ι]
    (G : Grammar A B) (M : Algebra A B X) (cls : X → ι)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (Cw : ℝ) (N : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ n ≥ N,
      weightedEntropy cls w (evolve G M (n + 1)) ≤
        Cw + r * weightedEntropy cls w (evolve G M n)) :
    BoundedEntropy G M := by
  have := Fintype.ofFinite ι
  let W : ℕ → ℝ := fun n => weightedEntropy cls w (evolve G M n)
  let B0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ W
  let Bw : ℝ := max B0 (Cw / (1 - r))
  have hBw_inv : Cw ≤ Bw * (1 - r) :=
    (div_le_iff₀ (sub_pos.mpr hr1)).mp (le_max_right _ _)
  have hW_ge : ∀ k, W (N + k) ≤ Bw := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact (Finset.le_sup' W (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans (le_max_left _ _)
    | succ k ih =>
      rw [← Nat.add_assoc]
      have hs := hstep (N + k) (Nat.le_add_right N k)
      linarith [mul_le_mul_of_nonneg_left ih hr0]
  have hW_all : ∀ n, W n ≤ Bw := by
    intro n
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' W (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
      exact hW_ge k
  let wmin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff _).mpr fun i _ => hw i
  refine ⟨Bw / wmin, fun n => ?_⟩
  rw [le_div_iff₀ hwmin_pos, ← sum_partEntropy cls (evolve G M n), Finset.sum_mul]
  calc
    ∑ i : ι, partEntropy cls (evolve G M n) i * wmin
        ≤ ∑ i : ι, w i * partEntropy cls (evolve G M n) i :=
      Finset.sum_le_sum fun i _ => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Finset.inf'_le w (Finset.mem_univ i)) (partEntropy_nonneg cls _ i)
    _ = W n := (weightedEntropy_eq_sum cls w (evolve G M n)).symm
    _ ≤ Bw := hW_all n

end Hstar.Diffusion.Quadratic
