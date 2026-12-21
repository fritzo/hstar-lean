module

public import Hstar.Diffusion.Quadratic.LevinSearch
public import Hstar.LambdaKappa.SharedMachine

/-!
# Levin universal search over `LambdaKappa` with shared-heap step cost

Connects `Hstar.Diffusion.Quadratic.LevinSearch` to the invariant shared-heap
Krivine machine `Hstar.LambdaKappa.SharedMachine`:

1. **`sharedDet_levinSearch_optimal`:** If a closed term `t : LambdaKappa 0`
   evaluates deterministically to `s'` in `T` shared steps, then under any
   sub-probability prior `μ : LambdaKappa 0 → ℝ` with `0 < μ t`, Levin
   universal search reaches allowance `≥ T + 1` on `t` in cumulative work
   `≤ 4 * (T + 1) / μ t`, while preserving exact `H*` denotation
   (`denote Fin.elim0 t = s'.denote`) and peak shared pointer-word memory
   `s'.sharedSize ≤ (nodes t + 2) * (T + 1)`.
2. **`sharedAngelic_levinSearch_optimal`:** The angelic analogue for `join`
   branching, preserving `s'.denote ≤ denote Fin.elim0 t` and the same work
   and bilinear memory bounds.
3. **`closedBench_sharedLevin_bound`:** Instantiates on the `EagerCappedGrowth`
   benchmark family `closedBench k`, achieving `T = 7 * k + 9` steps, cumulative
   Levin work `≤ 4 * (7 * k + 10) / μ (closedBench k)`, and peak heap size
   `3 * k + 4` (linear in `k`, versus `4 * 2^k + 1` expanded nodes under raw
   eager substitution).
-/

@[expose] public section
noncomputable section
namespace Hstar.LambdaKappa.SharedMachine

open Hstar.Diffusion.Quadratic

/-- **Deterministic shared-step Levin search:** Any closed `LambdaKappa` term
reaching `s'` in `T` deterministic shared steps is discovered by Levin
dovetailing in cumulative shared work at most `4 * (T + 1) / μ t`, with exact
`H*` denotation preservation and bilinear shared memory bound. -/
theorem sharedDet_levinSearch_optimal {μ : LambdaKappa 0 → ℝ}
    (hnonneg : ∀ t, 0 ≤ μ t) (hsum : Summable μ) (hle1 : ∑' t, μ t ≤ 1)
    {t : LambdaKappa 0} (hpos : 0 < μ t) {T : ℕ} {s' : State}
    (heval : DetSteps T (State.init t) s') :
    ∃ m : ℕ,
      T + 1 ≤ phaseAllowance μ m t ∧
      cumulWork μ m ≤ 4 * levinWork μ T t ∧
      LambdaKappa.denote Fin.elim0 t = s'.denote (heval.wf (State.wf_init t)) ∧
      s'.sharedSize ≤ (nodes t + 2) * (T + 1) := by
  obtain ⟨m, hall, hwork⟩ := levinSearch_optimal hnonneg hsum hle1 hpos T
  refine ⟨m, hall, hwork, ?_, heval.toAngelic.sharedSize_le_nodes t⟩
  rw [← State.denote_init t]
  exact heval.denote_eq (State.wf_init t)

/-- **Angelic shared-step Levin search:** Any closed `LambdaKappa` term with an
angelic witness trace of length `T` reaching `s'` is discovered by Levin
dovetailing in cumulative work at most `4 * (T + 1) / μ t`, with observation
soundness `s'.denote ≤ denote Fin.elim0 t` and bilinear shared memory bound. -/
theorem sharedAngelic_levinSearch_optimal {μ : LambdaKappa 0 → ℝ}
    (hnonneg : ∀ t, 0 ≤ μ t) (hsum : Summable μ) (hle1 : ∑' t, μ t ≤ 1)
    {t : LambdaKappa 0} (hpos : 0 < μ t) {T : ℕ} {s' : State}
    (heval : AngelicSteps T (State.init t) s') :
    ∃ m : ℕ,
      T + 1 ≤ phaseAllowance μ m t ∧
      cumulWork μ m ≤ 4 * levinWork μ T t ∧
      s'.denote (heval.wf (State.wf_init t)) ≤ LambdaKappa.denote Fin.elim0 t ∧
      s'.sharedSize ≤ (nodes t + 2) * (T + 1) := by
  obtain ⟨m, hall, hwork⟩ := levinSearch_optimal hnonneg hsum hle1 hpos T
  refine ⟨m, hall, hwork, ?_, heval.sharedSize_le_nodes t⟩
  rw [← State.denote_init t]
  exact heval.denote_le (State.wf_init t)

/-- On the `EagerCappedGrowth` benchmark family `closedBench k` (`10 * k + 11`
input nodes, `4 * 2^k + 1` expanded nodes under raw eager substitution), Levin
search with shared-heap evaluation reaches `TOP` in `7 * k + 9` steps, peak heap
size `3 * k + 4`, and cumulative Levin work `≤ 4 * (7 * k + 10) / μ (closedBench k)`. -/
theorem closedBench_sharedLevin_bound {μ : LambdaKappa 0 → ℝ}
    (hnonneg : ∀ t, 0 ≤ μ t) (hsum : Summable μ) (hle1 : ∑' t, μ t ≤ 1)
    (k : ℕ) (hpos : 0 < μ (closedBench k)) :
    ∃ (m : ℕ) (h' : Heap),
      DetSteps (7 * k + 9) (State.init (closedBench k)) ⟨h', 0, .top, Fin.elim0, []⟩ ∧
      h'.length = 3 * k + 4 ∧
      7 * k + 10 ≤ phaseAllowance μ m (closedBench k) ∧
      cumulWork μ m ≤ 4 * levinWork μ (7 * k + 9) (closedBench k) := by
  obtain ⟨h', heval, hlen⟩ := closedBench_linear_shared_eval k
  obtain ⟨m, hall, hwork, _, _⟩ :=
    sharedDet_levinSearch_optimal hnonneg hsum hle1 hpos heval
  exact ⟨m, h', heval, hlen, hall, hwork⟩

end Hstar.LambdaKappa.SharedMachine
