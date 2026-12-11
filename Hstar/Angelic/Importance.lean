module

public import Hstar.Angelic.Complexity
public import Hstar.Angelic.Memo
public import Hstar.Angelic.Restart
import Mathlib.Tactic.Positivity.Finset

/-!
# Self-normalized importance sampling for angelic rollouts

For a fixed fuel cutoff and frozen step relation (including a frozen `BOT`
cache) and oracle, repeating independent trials until the first acceptance
draws a winning trace `ds` with probability `pathMass ds / success step q C x`.
Weighting each drawn trace by `w ds / exp (-crossEntropy (ds.map Prod.snd))`
cancels the unknown normalizing constant `Z_succ = success step q C x`, giving
exact self-normalized importance weights. Deduplicating traces onto canonical
witnesses preserves unbiasedness when each canonical witness is weighted by
its aggregated proposal mass across its fiber of winning traces.

Unexpectedly, online `BOT`-cache or oracle updates across retries preserve
unbiasedness *if* every winning witness retains positive mass on every reached
trial and the trial-local `exp (-H_k)` is used (the expected attempt count
`∑ S_k` cancels). In contrast, varying fuel cutoffs such as the Luby schedule
`phaseCutoffs` give zero mass to slow witnesses on short-cutoff trials,
creating a sharp bias toward fast-reducing witnesses even with trial-local
`exp (-H_k)`. Likewise, weighting online-cached samples by a stale
(pre-cache) `exp (-H_0)` breaks unbiasedness.
-/

@[expose] public section

namespace Hstar.Angelic

open Finset

variable {σ : Type*}

/-- Enumerate all winning traces of a finite-cutoff rollout, recording each
binary choice and its conditional oracle probability. -/
def winningTraces (step : σ → Step σ) (q : Oracle σ) : Nat → σ → List (List (Bool × ℝ))
  | 0, _ => []
  | n + 1, x =>
    match step x with
    | .accept => [[]]
    | .reject => []
    | .forced y => winningTraces step q n y
    | .branch l r =>
      (winningTraces step q n l).map (fun ds => (false, q.left x) :: ds) ++
      (winningTraces step q n r).map (fun ds => (true, 1 - q.left x) :: ds)

theorem winningTraces_sum_pathMass (step : σ → Step σ) (q : Oracle σ) (fuel : Nat) (x : σ) :
    ((winningTraces step q fuel x).map pathMass).sum = success step q fuel x := by
  induction fuel generalizing x with
  | zero => simp [winningTraces, success]
  | succ n ih =>
    simp only [winningTraces, success]
    cases hs : step x with
    | accept => simp [pathMass]
    | reject => simp
    | forced y => exact ih y
    | branch l r =>
      have hmul (a : ℝ) (b : Bool) (ts : List (List (Bool × ℝ))) :
          ((ts.map fun ds => (b, a) :: ds).map pathMass).sum = a * (ts.map pathMass).sum := by
        induction ts with
        | nil => simp
        | cons ds ts ih' =>
          simp only [List.map_cons, List.sum_cons, pathMass, List.prod_cons] at ih' ⊢
          rw [ih']
          ring
      simp only [List.map_append, List.sum_append, hmul, ih l, ih r]

theorem winningTraces_mem_winning {step : σ → Step σ} {q : Oracle σ} {fuel : Nat} {x : σ}
    {ds : List (Bool × ℝ)} (h : ds ∈ winningTraces step q fuel x) :
    ∃ n ≤ fuel, Winning step q x n ds := by
  induction fuel generalizing x ds with
  | zero => simp [winningTraces] at h
  | succ n ih =>
    simp only [winningTraces] at h
    cases hs : step x with
    | accept =>
      rw [hs] at h
      simp only [List.mem_singleton] at h
      subst ds
      exact ⟨1, by omega, .accept hs⟩
    | reject =>
      rw [hs] at h
      simp at h
    | forced y =>
      rw [hs] at h
      obtain ⟨m, hm, hw⟩ := ih h
      exact ⟨m + 1, Nat.succ_le_succ hm, .forced hs hw⟩
    | branch l r =>
      rw [hs] at h
      simp only [List.mem_append, List.mem_map] at h
      rcases h with ⟨ds', hds', rfl⟩ | ⟨ds', hds', rfl⟩
      · obtain ⟨m, hm, hw⟩ := ih hds'
        exact ⟨m + 1, Nat.succ_le_succ hm, .left hs hw⟩
      · obtain ⟨m, hm, hw⟩ := ih hds'
        exact ⟨m + 1, Nat.succ_le_succ hm, .right hs hw⟩

theorem winningTraces_prob_pos {step : σ → Step σ} {q : Oracle σ} (hq : q.FullSupport)
    {fuel : Nat} {x : σ} {ds : List (Bool × ℝ)} (h : ds ∈ winningTraces step q fuel x) :
    ∀ a ∈ ds, 0 < a.2 := by
  obtain ⟨_, hn, hw⟩ := winningTraces_mem_winning h
  clear h hn
  induction hw with
  | accept => simp
  | forced _ _ ih => exact ih
  | left _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (hq _).1
    · exact ih a ha'
  | right _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact sub_pos.mpr (hq _).2
    · exact ih a ha'

/-- In independent identical trials with per-trial success probability `Z`, the
probability that the first successful trial produces a trace of single-trial
mass `p` is `∑' k, (1 - Z)^k * p`. -/
noncomputable def firstSuccessProb (Z p : ℝ) : ℝ :=
  ∑' k : Nat, (1 - Z) ^ k * p

/-- Stopping at the first witness under a fixed cutoff and frozen oracle draws
each winning trace from `q(π | success) = pathMass π / Z_succ`. -/
theorem firstSuccessProb_eq_div {Z : ℝ} (hZ : 0 < Z) (hZ' : Z ≤ 1) (p : ℝ) :
    firstSuccessProb Z p = p / Z := by
  unfold firstSuccessProb
  rw [tsum_mul_right, expectedAttempts_eq_inv hZ hZ', div_eq_mul_inv, mul_comm]

/-- Self-normalized importance weight for a trace using `exp (-H(ds))`. -/
noncomputable def expISWeight (w : List (Bool × ℝ) → ℝ) (ds : List (Bool × ℝ)) : ℝ :=
  w ds / Real.exp (-crossEntropy (ds.map Prod.snd))

/-- For a fixed fuel cutoff `C` and frozen step relation and oracle, stopping
at the first witness and weighting by `w ds / exp (-H(ds))` cancels `Z_succ`
on self-normalization, yielding exact target expectations over all winning
traces. -/
theorem selfNormalizedIS_unbiased (step : σ → Step σ) (q : Oracle σ) (hq : q.FullSupport)
    (C : Nat) (x : σ) (hZ : 0 < success step q C x)
    (w f : List (Bool × ℝ) → ℝ) :
    let ts := winningTraces step q C x
    let Z := success step q C x
    ((ts.map fun ds => firstSuccessProb Z (pathMass ds) * expISWeight w ds * f ds).sum) /
    ((ts.map fun ds => firstSuccessProb Z (pathMass ds) * expISWeight w ds).sum) =
      (ts.map fun ds => w ds * f ds).sum / (ts.map w).sum := by
  intro ts Z
  have hZ1 : Z ≤ 1 := (success_bounds step q C x).2
  have hterm (g : List (Bool × ℝ) → ℝ) :
      (ts.map fun ds => firstSuccessProb Z (pathMass ds) * expISWeight w ds * g ds).sum =
        (ts.map fun ds => w ds * g ds).sum / Z := by
    have hmap :
        (ts.map fun ds => firstSuccessProb Z (pathMass ds) * expISWeight w ds * g ds) =
        (ts.map fun ds => w ds * g ds / Z) := by
      refine List.map_congr_left fun ds hds => ?_
      have hpos := winningTraces_prob_pos hq hds
      have hpm : pathMass ds = Real.exp (-crossEntropy (ds.map Prod.snd)) :=
        pathMass_eq_exp ds hpos
      have hexp : Real.exp (-crossEntropy (ds.map Prod.snd)) ≠ 0 := (Real.exp_pos _).ne'
      rw [firstSuccessProb_eq_div hZ hZ1, expISWeight, hpm]
      dsimp only [Z]
      field_simp [hZ.ne', hexp]
    rw [hmap]
    clear hmap
    induction ts with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_div]
  have hnum := hterm f
  have hden := hterm (fun _ => 1)
  simp only [mul_one] at hden
  rw [hnum, hden, div_div_div_cancel_right₀ hZ.ne']

/-- Aggregated proposal mass of a canonical witness `u` across all winning
traces mapping to `u`. -/
def canonicalMass {ω : Type*} [DecidableEq ω]
    (ts : List (List (Bool × ℝ))) (canon : List (Bool × ℝ) → ω) (u : ω) : ℝ :=
  ((ts.filter fun ds => canon ds = u).map pathMass).sum

theorem canonicalMass_pos {ω : Type*} [DecidableEq ω]
    {step : σ → Step σ} {q : Oracle σ} (hq : q.FullSupport) {C : Nat} {x : σ}
    (canon : List (Bool × ℝ) → ω) {u : ω}
    (hu : u ∈ (winningTraces step q C x).map canon) :
    0 < canonicalMass (winningTraces step q C x) canon u := by
  obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hu
  have hmem : ds ∈ (winningTraces step q C x).filter (fun ds' => canon ds' = canon ds) := by
    simp [hds]
  have hnonneg : ∀ r ∈ ((winningTraces step q C x).filter
      (fun ds' => canon ds' = canon ds)).map pathMass, 0 ≤ r := by
    intro r hr
    obtain ⟨ds', hds', rfl⟩ := List.mem_map.mp hr
    have hds'' : ds' ∈ winningTraces step q C x := (List.mem_filter.mp hds').1
    obtain ⟨_, _, hw⟩ := winningTraces_mem_winning hds''
    exact (hw.mass_pos hq).le
  have hpos : 0 < pathMass ds := by
    obtain ⟨_, _, hw⟩ := winningTraces_mem_winning hds
    exact hw.mass_pos hq
  exact lt_of_lt_of_le hpos (List.single_le_sum hnonneg (pathMass ds)
    (List.mem_map.mpr ⟨ds, hmem, rfl⟩))

/-- Canonical deduplication preserves self-normalized importance-sampling
unbiasedness when each deduplicated witness `u` is weighted by its aggregated
proposal mass `canonicalMass`. -/
theorem selfNormalizedIS_canonical_unbiased {ω : Type*} [DecidableEq ω]
    (step : σ → Step σ) (q : Oracle σ) (hq : q.FullSupport)
    (C : Nat) (x : σ) (hZ : 0 < success step q C x)
    (canon : List (Bool × ℝ) → ω) (w f : ω → ℝ) :
    let ts := winningTraces step q C x
    let supp := (ts.map canon).dedup
    let Z := success step q C x
    ((supp.map fun u =>
      firstSuccessProb Z (canonicalMass ts canon u) *
        (w u / canonicalMass ts canon u) * f u).sum) /
    ((supp.map fun u =>
      firstSuccessProb Z (canonicalMass ts canon u) *
        (w u / canonicalMass ts canon u)).sum) =
      (supp.map fun u => w u * f u).sum / (supp.map w).sum := by
  intro ts supp Z
  have hZ1 : Z ≤ 1 := (success_bounds step q C x).2
  have hterm (g : ω → ℝ) :
      (supp.map fun u =>
        firstSuccessProb Z (canonicalMass ts canon u) *
          (w u / canonicalMass ts canon u) * g u).sum =
        (supp.map fun u => w u * g u).sum / Z := by
    have hmap :
        (supp.map fun u =>
          firstSuccessProb Z (canonicalMass ts canon u) *
            (w u / canonicalMass ts canon u) * g u) =
        (supp.map fun u => w u * g u / Z) := by
      refine List.map_congr_left fun u hu => ?_
      have hu' : u ∈ ts.map canon := List.mem_dedup.mp hu
      have hpos : canonicalMass ts canon u ≠ 0 := (canonicalMass_pos hq canon hu').ne'
      rw [firstSuccessProb_eq_div hZ hZ1]
      dsimp only [Z]
      field_simp [hZ.ne', hpos]
    rw [hmap]
    clear hmap
    induction supp with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_div]
  have hnum := hterm f
  have hden := hterm (fun _ => 1)
  simp only [mul_one] at hden
  rw [hnum, hden, div_div_div_cancel_right₀ hZ.ne']

/-- Unexpected positive side condition: across any finite sequence of adaptive
trials with survival probabilities `S k`, if every witness `i` retains positive
single-trial probability `q k i > 0` on every trial `k`, then weighting by the
trial-local `w i / q k i` remains unbiased because `∑ S k` cancels. -/
theorem adaptive_trialLocal_IS_unbiased {ι : Type*} [Fintype ι] (K : Nat)
    (S : Fin K → ℝ) (q : Fin K → ι → ℝ) (hq : ∀ k i, q k i ≠ 0)
    (hS : (∑ k, S k) ≠ 0) (w f : ι → ℝ) :
    (∑ k, S k * ∑ i, q k i * (w i / q k i) * f i) /
    (∑ k, S k * ∑ i, q k i * (w i / q k i)) =
      (∑ i, w i * f i) / (∑ i, w i) := by
  have hterm (g : ι → ℝ) :
      (∑ k, S k * ∑ i, q k i * (w i / q k i) * g i) = (∑ k, S k) * (∑ i, w i * g i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk := hq k i
    field_simp [hk]
  have hnum := hterm f
  have hden := hterm (fun _ => 1)
  simp only [mul_one] at hden
  rw [hnum, hden, mul_div_mul_left _ _ hS]

section Counterexamples

/-- A 5-state machine with one fast accepting witness (left, cost 2) and one
slow accepting witness (right, cost 4), both with a single binary decision. -/
def fastSlowStep : Fin 5 → Step (Fin 5)
  | 0 => .branch 1 2
  | 1 => .accept
  | 2 => .forced 3
  | 3 => .forced 4
  | 4 => .accept

/-- A fair binary oracle on `Fin 5`. -/
noncomputable def fairFin5Oracle : Oracle (Fin 5) :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩

/-- Stopping probability of a predicate `P` on winning traces along a finite
cutoff schedule, halting at the first successful trial. -/
def scheduleHitProb (step : σ → Step σ) (q : Oracle σ) (x : σ)
    (P : List (Bool × ℝ) → Bool) : List Nat → ℝ
  | [] => 0
  | c :: cs =>
    (((winningTraces step q c x).filter P).map pathMass).sum +
      (1 - success step q c x) * scheduleHitProb step q x P cs

/-- Predicate selecting the fast (left) witness trace. -/
def isFastTrace : List (Bool × ℝ) → Bool
  | (false, _) :: _ => true
  | _ => false

/-- Predicate selecting the slow (right) witness trace. -/
def isSlowTrace : List (Bool × ℝ) → Bool
  | (true, _) :: _ => true
  | _ => false

private theorem fastSlow_traces_1 :
    winningTraces fastSlowStep fairFin5Oracle 1 0 = [] := rfl

private theorem fastSlow_traces_2 :
    winningTraces fastSlowStep fairFin5Oracle 2 0 = [[(false, 1 / 2)]] := rfl

private theorem fastSlow_traces_4 :
    winningTraces fastSlowStep fairFin5Oracle 4 0 = [[(false, 1 / 2)], [(true, 1 / 2)]] := by
  simp [winningTraces, fastSlowStep, fairFin5Oracle]
  norm_num

private theorem fastSlow_success_1 :
    success fastSlowStep fairFin5Oracle 1 0 = 0 := by
  norm_num [success, fastSlowStep, fairFin5Oracle]

private theorem fastSlow_success_2 :
    success fastSlowStep fairFin5Oracle 2 0 = 1 / 2 := by
  norm_num [success, fastSlowStep, fairFin5Oracle]

private theorem fastSlow_success_4 :
    success fastSlowStep fairFin5Oracle 4 0 = 1 := by
  norm_num [success, fastSlowStep, fairFin5Oracle]

/-- Under the Luby phased cutoff schedule `phaseCutoffs 0 ++ phaseCutoffs 1 ++
phaseCutoffs 2`, both the fast (cost 2) and slow (cost 4) witnesses have the
exact same single-path cross-entropy `log 2` (`exp (-H) = 1/2`), yet stopping
at the first witness selects the fast witness with probability `15/16` and the
slow witness with probability `1/16`. Consequently, naive self-normalized
importance sampling using `exp (-H)` is biased `15:1` toward the fast witness
(giving `15/16` instead of the unbiased `1/2`). -/
theorem luby_schedule_naive_IS_biased :
    let sched := phaseCutoffs 0 ++ phaseCutoffs 1 ++ phaseCutoffs 2
    let pFast := scheduleHitProb fastSlowStep fairFin5Oracle 0 isFastTrace sched
    let pSlow := scheduleHitProb fastSlowStep fairFin5Oracle 0 isSlowTrace sched
    let eFast := Real.exp (-crossEntropy [1 / 2])
    let eSlow := Real.exp (-crossEntropy [1 / 2])
    eFast = 1 / 2 ∧ eSlow = 1 / 2 ∧
    pFast = 15 / 16 ∧ pSlow = 1 / 16 ∧
    (pFast * (1 / eFast)) / (pFast * (1 / eFast) + pSlow * (1 / eSlow)) = 15 / 16 ∧
    (pFast * (1 / pFast)) / (pFast * (1 / pFast) + pSlow * (1 / pSlow)) = 1 / 2 := by
  have he : Real.exp (-crossEntropy [1 / 2]) = 1 / 2 := by
    have h := prod_eq_exp_neg_crossEntropy [1 / 2] (by simp)
    simpa using h.symm
  have hsched : phaseCutoffs 0 ++ phaseCutoffs 1 ++ phaseCutoffs 2 =
      [1, 1, 1, 2, 1, 1, 1, 1, 2, 2, 4] := by decide
  have hfast : scheduleHitProb fastSlowStep fairFin5Oracle 0 isFastTrace
      (phaseCutoffs 0 ++ phaseCutoffs 1 ++ phaseCutoffs 2) = 15 / 16 := by
    rw [hsched]
    simp only [scheduleHitProb, fastSlow_traces_1, fastSlow_traces_2, fastSlow_traces_4,
      fastSlow_success_1, fastSlow_success_2, fastSlow_success_4, List.filter, isFastTrace,
      pathMass, List.map, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
    norm_num
  have hslow : scheduleHitProb fastSlowStep fairFin5Oracle 0 isSlowTrace
      (phaseCutoffs 0 ++ phaseCutoffs 1 ++ phaseCutoffs 2) = 1 / 16 := by
    rw [hsched]
    simp only [scheduleHitProb, fastSlow_traces_1, fastSlow_traces_2, fastSlow_traces_4,
      fastSlow_success_1, fastSlow_success_2, fastSlow_success_4, List.filter, isSlowTrace,
      pathMass, List.map, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
    norm_num
  refine ⟨he, he, hfast, hslow, ?_, ?_⟩
  · rw [hfast, hslow, he]; norm_num
  · rw [hfast, hslow]; norm_num

/-- A 4-state machine illustrating online `BOT`-cache updates: state `0`
branches to `1` (which branches to reject `2` or accept `3`) and accept `3`.
Before caching `2`, the left witness has mass `1/4` and the right has mass
`1/2`. After caching `2`, `memoStep` turns `1` into `.forced 3`, raising the
left witness's mass to `1/2`. -/
def onlineCacheStep : Fin 4 → Step (Fin 4)
  | 0 => .branch 1 3
  | 1 => .branch 2 3
  | 2 => .reject
  | 3 => .accept

/-- Fair oracle on `Fin 4`. -/
noncomputable def fairFin4Oracle : Oracle (Fin 4) :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩

/-- Cache containing the certified rejection state `2`. -/
def cacheState2 (x : Fin 4) : Bool := decide (x = 2)

/-- If a first trial runs uncached and, upon hitting the rejecting state `2`
(probability `1/4`), caches `2` and retries with `memoStep`, then stopping at
the first witness draws the left witness with probability `3/8` and the right
with `5/8`. Weighting by the stale pre-cache `exp (-H_0)` (`1/4` vs `1/2`)
gives `6/11 ≠ 1/2`, biasing toward the cached branch. -/
theorem online_cache_stale_IS_biased :
    let qPreLeft := pathMass [(false, (1 / 2 : ℝ)), (true, 1 / 2)]
    let qPreRight := pathMass [(true, (1 / 2 : ℝ))]
    let qPostLeft := pathMass [(false, (1 / 2 : ℝ))]
    let qPostRight := pathMass [(true, (1 / 2 : ℝ))]
    let pLeft := qPreLeft + (1 / 4 : ℝ) * qPostLeft
    let pRight := qPreRight + (1 / 4 : ℝ) * qPostRight
    winningTraces onlineCacheStep fairFin4Oracle 3 0 =
      [[(false, 1 / 2), (true, 1 / 2)], [(true, 1 / 2)]] ∧
    winningTraces (memoStep onlineCacheStep cacheState2) fairFin4Oracle 3 0 =
      [[(false, 1 / 2)], [(true, 1 / 2)]] ∧
    pLeft = 3 / 8 ∧ pRight = 5 / 8 ∧
    (pLeft * (1 / qPreLeft)) / (pLeft * (1 / qPreLeft) + pRight * (1 / qPreRight)) = 6 / 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [winningTraces, onlineCacheStep, fairFin4Oracle]; norm_num
  · simp [winningTraces, memoStep, onlineCacheStep, cacheState2, fairFin4Oracle]; norm_num
  · norm_num [pathMass]
  · norm_num [pathMass]
  · norm_num [pathMass]

end Counterexamples

end Hstar.Angelic
