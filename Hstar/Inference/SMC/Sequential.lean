module

import Mathlib.Analysis.Normed.Group.Continuity
public import Hstar.Inference.PPL.Elimination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Sequential reweighting with nested queries and systematic resampling

A finite filter evaluates each likelihood against the current population.
The resampling grid may change adaptively and resampling may be skipped.
-/

@[expose] public noncomputable section

namespace Hstar.Inference.SMC

open Filter Topology PPL

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Left endpoint of the cumulative mass interval. -/
def left (x : I → ℝ) (i : I) : ℝ := ∑ j ∈ Finset.univ.filter (· < i), x j

/-- Fraction of a shifted regular grid falling in a mass interval.
The shift is expressed in grid spacings. -/
def systematic (n : ℕ) (s : ℝ) (x : I → ℝ) (i : I) : ℝ :=
  ((⌊n * (left x i + x i) + s⌋ : ℝ) - ⌊n * left x i + s⌋) / n

/-- The two endpoint rounding errors differ by at most one grid spacing. -/
theorem systematic_error {n : ℕ} (hn : 0 < n) (s : ℝ) (x : I → ℝ) (i : I) :
    |systematic n s x i - x i| ≤ 1 / (n : ℝ) := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  let a := n * left x i + s
  let b := n * (left x i + x i) + s
  have eq : systematic n s x i - x i = (Int.fract a - Int.fract b) / n := by
    unfold systematic
    rw [Int.fract, Int.fract]
    dsimp only [a, b]
    field_simp
    ring
  rw [eq, abs_div, abs_of_pos h]
  apply div_le_div_of_nonneg_right _ h.le
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (Int.fract_nonneg b)).trans
    (Int.fract_lt_one a).le, (sub_le_self _ (Int.fract_nonneg a)).trans (Int.fract_lt_one b).le⟩

/-- A missing shift skips resampling. -/
def resample (n : ℕ) (s : Option ℝ) (x : I → ℝ) : I → ℝ :=
  match s with
  | none => x
  | some t => systematic n t x

theorem resample_limit {X : ℕ → I → ℝ} {x : I → ℝ} (hx : Tendsto X atTop (𝓝 x))
    (s : ℕ → Option ℝ) : Tendsto (fun n => resample n (s n) (X n)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hx i) _ (half_pos hε)] with n hn he hi
  refine (dist_triangle _ (X n i) _).trans_lt ((add_lt_add ?_ hi).trans_eq (add_halves ε))
  cases h : s n with
  | none => simpa [resample] using half_pos hε
  | some t =>
    rw [Real.dist_eq]
    exact (systematic_error hn t _ _).trans_lt he

/-- Exact propagation of masses by a transition matrix. -/
def transport (K : I → I → ℝ) (x : I → ℝ) (j : I) : ℝ := ∑ i, x i * K i j

omit [LinearOrder I] in
private theorem transport_diff {X : ℕ → I → ℝ} {x : I → ℝ} (hx : Tendsto X atTop (𝓝 x))
    (K : ℕ → I → I → ℝ) (hk : ∀ n i j, |K n i j| ≤ 1) (j : I) :
    Tendsto (fun n => transport (K n) (X n) j - transport (K n) x j) atTop (𝓝 0) := by
  have h (i : I) : Tendsto (fun n => (X n i - x i) * K n i j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n => |X n i - x i|) atTop (𝓝 0) by
      simpa using ((tendsto_pi_nhds.mp hx i).sub_const (x i)).abs)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hk n i j)
  have diff := tendsto_finsetSum Finset.univ (fun i _ => h i)
  simpa [transport, sub_mul, Finset.sum_sub_distrib] using diff

omit [LinearOrder I] in
/-- Kernels can change with the population size. Only their action on the
limiting law has to converge to that law. -/
theorem transport_limit {X : ℕ → I → ℝ} {x : I → ℝ} (hx : Tendsto X atTop (𝓝 x))
    (K : ℕ → I → I → ℝ) (hk : ∀ n i j, |K n i j| ≤ 1)
    (hs : Tendsto (fun n => transport (K n) x) atTop (𝓝 x)) :
    Tendsto (fun n => transport (K n) (X n)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simpa using (transport_diff hx K hk j).add (tendsto_pi_nhds.mp hs j)

omit [LinearOrder I] in
/-- Invariance for the current approximate target implies asymptotic
invariance for the limit, even if the matrices themselves oscillate. -/
theorem invariant_limit {X : ℕ → I → ℝ} {x : I → ℝ} (hx : Tendsto X atTop (𝓝 x))
    (K : ℕ → I → I → ℝ) (hk : ∀ n i j, |K n i j| ≤ 1)
    (hs : ∀ n, transport (K n) (X n) = X n) :
    Tendsto (fun n => transport (K n) x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have h := transport_diff hx K hk j
  simp only [hs] at h
  simpa using (tendsto_pi_nhds.mp hx j).sub h

/-- For each source, allocate its mass among destinations on a separate
shifted grid of spacing 1/n. A missing shift propagates that row exactly.
When source masses are counts divided by n, shifted rows preserve counts. -/
def move (n : ℕ) (shift : I → Option ℝ) (K : I → I → ℝ) (x : I → ℝ) (j : I) : ℝ :=
  ∑ i, resample n (shift i) (fun z => x i * K i z) j

theorem move_limit {X : ℕ → I → ℝ} {x : I → ℝ} (hx : Tendsto X atTop (𝓝 x))
    (K : ℕ → I → I → ℝ) (hk : ∀ n i j, |K n i j| ≤ 1)
    (hs : Tendsto (fun n => transport (K n) x) atTop (𝓝 x))
    (shift : ℕ → I → Option ℝ) :
    Tendsto (fun n => move n (shift n) (K n) (X n)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have h (i : I) : Tendsto (fun n =>
      resample n (shift n i) (fun z => X n i * K n i z) j - X n i * K n i j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs]
    cases e : shift n i with
    | none => simp [resample]
    | some t => exact systematic_error hn t (fun z => X n i * K n i z) j
  have diff := tendsto_finsetSum Finset.univ (fun i _ => h i)
  simpa [move, transport, Finset.sum_sub_distrib] using
    diff.add (tendsto_pi_nhds.mp (transport_limit hx K hk hs) j)

/-- A population-dependent likelihood for each state. -/
abbrev Likelihood (I : Type*) := I → Query I

def evidence (q : Likelihood I) (x : I → ℝ) : ℝ := ∑ i, x i * (q i).eval x

def posterior (q : Likelihood I) (x : I → ℝ) (i : I) : ℝ :=
  x i * (q i).eval x / evidence q x

def reweight (q : Likelihood I) (x : I → ℝ) (i : I) : ℝ :=
  x i * (q i).compile x / ∑ j, x j * (q j).compile x

omit [LinearOrder I] in
theorem reweight_limit {X : ℕ → I → ℝ} {x : I → ℝ} (hx : Tendsto X atTop (𝓝 x))
    (q : Likelihood I) (hr : ∀ i, (q i).Regular x) (hz : evidence q x ≠ 0) :
    Tendsto (fun n => reweight q (X n)) atTop (𝓝 (posterior q x)) := by
  have h (i : I) := (tendsto_pi_nhds.mp hx i).mul ((q i).consistent (hr i) hx)
  exact tendsto_pi_nhds.mpr fun i => (h i).div (tendsto_finsetSum _ fun j _ => h j) hz

/-- A finite horizon of nested observations. At each step resample
optionally, then propagate each row exactly or by systematic moves.
All shifts and the transport matrix may depend on the history. At each
step either asymptotic invariance of the exact posterior or exact
invariance of the empirical posterior suffices. -/
theorem sequential_limit (q : ℕ → Likelihood I) (x : ℕ → I → ℝ)
    (X : ℕ → ℕ → I → ℝ) (s : ℕ → ℕ → Option ℝ) (t : ℕ → ℕ → I → Option ℝ) (K : ℕ → ℕ → I → I → ℝ)
    (init : Tendsto (X 0) atTop (𝓝 (x 0)))
    (step : ∀ k, x (k + 1) = posterior (q k) (x k))
    (run : ∀ k n, X (k + 1) n = move n (t k n) (K k n)
      (resample n (s k n) (reweight (q k) (X k n))))
    (reg : ∀ k i, (q k i).Regular (x k)) (hz : ∀ k, evidence (q k) (x k) ≠ 0)
    (hk : ∀ k n i j, |K k n i j| ≤ 1)
    (hs : ∀ k, Tendsto (fun n => transport (K k n) (x (k + 1))) atTop (𝓝 (x (k + 1))) ∨
      ∀ n, transport (K k n) (reweight (q k) (X k n)) = reweight (q k) (X k n)) :
    ∀ k, Tendsto (X k) atTop (𝓝 (x k)) := by
  intro k
  induction k with
  | zero => exact init
  | succ k ih =>
    have h := reweight_limit ih (q k) (reg k) (hz k)
    rw [← step k] at h
    rw [funext (run k)]
    exact move_limit (resample_limit h (s k)) (K k) (hk k)
      ((hs k).elim id (invariant_limit h (K k) (hk k))) (t k)

end Hstar.Inference.SMC
