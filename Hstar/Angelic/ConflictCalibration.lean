module

public import Hstar.Angelic.Adaptation
public import Hstar.Angelic.Memo

/-!
# Conflict accumulation and calibration on surviving paths

When angelic search accumulates certified `BOT` refutations in a (possibly
bounded-memory, evicting) cache `cached`, masking cached children via
`memoStep` turns branches with one dead sibling into `.forced` steps.

We prove:
1. **Soundness of certified and bounded-memory caches**: Any cache backed by
   `Refutes` certificates is sound for every oracle, and arbitrary eviction
   preserves soundness.
2. **Monotonicity of success and adaptive attempts**: Adding sound `BOT`
   refutations never decreases `success` at any fuel deadline and never
   increases `adaptiveAttempts`. Any bounded-memory sound cache stays at least
   as strong as the uncached baseline.
3. **Surviving-path calibration and oracle-error reduction**: Every winning
   path `ds` of the uncached machine survives under any sound cache as a
   winning path `ds'` of the same fuel with `ds'.length ≤ ds.length` and
   `pathMass ds ≤ pathMass ds'`. Under an imperfect oracle `q'` with per-decision
   multiplicative calibration factor `c ∈ (0, 1]` relative to an ideal oracle
   `q`, every masked branch bypasses `q'`, tightening the path calibration
   factor from `c ^ ds.length` to `c ^ ds'.length`.
-/

@[expose] public section

namespace Hstar.Angelic

open scoped ENNReal

variable {σ : Type*}

/-- A cache is sound for `(step, q)` when every cached state has zero success
probability at every fuel deadline. -/
def SoundCache (step : σ → Step σ) (q : Oracle σ) (cached : σ → Bool) : Prop :=
  ∀ x, cached x = true → ∀ n, success step q n x = 0

/-- Any cache backed by finite `Refutes` certificates is sound for every oracle. -/
theorem soundCache_of_refutes (step : σ → Step σ) (q : Oracle σ) (cached : σ → Bool)
    (hcert : ∀ x, cached x = true → ∃ cost, Refutes step x cost) :
    SoundCache step q cached := by
  intro x hx n
  obtain ⟨_, href⟩ := hcert x hx
  exact href.success_eq_zero q n

/-- Evicting entries from a sound cache (bounded-memory replacement) preserves soundness. -/
theorem SoundCache.of_subset {step : σ → Step σ} {q : Oracle σ} {c₁ c₂ : σ → Bool}
    (hsub : ∀ x, c₁ x = true → c₂ x = true) (h₂ : SoundCache step q c₂) :
    SoundCache step q c₁ :=
  fun x hx => h₂ x (hsub x hx)

/-- The empty cache is always sound. -/
theorem soundCache_empty (step : σ → Step σ) (q : Oracle σ) :
    SoundCache step q (fun _ => false) := by
  intro x hx; simp at hx

/-- Under a full-support oracle, a sound cache never contains a state from
which a winning path exists. -/
theorem SoundCache.not_cached_of_winning {step : σ → Step σ} {q : Oracle σ}
    (hq : q.FullSupport) {cached : σ → Bool} (hsound : SoundCache step q cached)
    {x : σ} {n : Nat} {ds : List (Bool × ℝ)} (hw : Winning step q x n ds) :
    cached x = false := by
  cases hc : cached x with
  | false => rfl
  | true =>
    have hpos : 0 < pathMass ds := hw.mass_pos hq
    have hle : pathMass ds ≤ success step q n x := hw.mass_le_success le_rfl
    have hzero : success step q n x = 0 := hsound x hc n
    linarith

/-- Soundly cached states also have zero success under `memoStep`. -/
theorem SoundCache.memo_success_eq_zero {step : σ → Step σ} {q : Oracle σ}
    (hq : q.FullSupport) {cached : σ → Bool} (hsound : SoundCache step q cached)
    {x : σ} (hx : cached x = true) (n : Nat) :
    success (memoStep step cached) q n x = 0 := by
  have hiff := memo_success_pos_iff step q hq cached hsound n x
  have hnn := (success_bounds (memoStep step cached) q n x).1
  by_contra hne
  have hpos : 0 < success (memoStep step cached) q n x := lt_of_le_of_ne hnn (Ne.symm hne)
  have hpos' := hiff.mp hpos
  rw [hsound x hx n] at hpos'
  exact lt_irrefl 0 hpos'

/-- **Monotonicity under conflict accumulation:** adding sound `BOT` refutations
(`c₁ ≤ c₂` with `c₂` sound) monotonically increases (or preserves) `success`
at every fuel deadline and every state. -/
theorem success_memoStep_mono {step : σ → Step σ} {q : Oracle σ} (hq : q.FullSupport)
    {c₁ c₂ : σ → Bool} (hsub : ∀ x, c₁ x = true → c₂ x = true)
    (hsound₂ : SoundCache step q c₂) (fuel : Nat) (x : σ) :
    success (memoStep step c₁) q fuel x ≤ success (memoStep step c₂) q fuel x := by
  have hsound₁ : SoundCache step q c₁ := hsound₂.of_subset hsub
  induction fuel generalizing x with
  | zero => simp [success]
  | succ n ih =>
    cases hs : step x with
    | accept => simp [success, memoStep, hs]
    | reject => simp [success, memoStep, hs]
    | forced y => simpa [success, memoStep, hs] using ih y
    | branch l r =>
      have hl_nn := (success_bounds (memoStep step c₁) q n l).1
      have hr_nn := (success_bounds (memoStep step c₁) q n r).1
      have hql := q.nonneg x
      have hqr := sub_nonneg.mpr (q.le_one x)
      cases hc1l : c₁ l <;> cases hc1r : c₁ r
      · -- neither cached in c₁
        cases hc2l : c₂ l <;> cases hc2r : c₂ r
        · simp only [memoStep, hs, hc1l, hc1r, hc2l, hc2r, success]
          exact add_le_add (mul_le_mul_of_nonneg_left (ih l) hql)
            (mul_le_mul_of_nonneg_left (ih r) hqr)
        · -- r newly cached in c₂: c₁ r = false, c₂ r = true
          have hr0 : success (memoStep step c₁) q n r = 0 := by
            have := ih r
            rw [hsound₂.memo_success_eq_zero hq hc2r n] at this
            exact le_antisymm this hr_nn
          simp only [memoStep, hs, hc1l, hc1r, hc2l, hc2r, success, hr0, mul_zero, add_zero]
          calc
            q.left x * success (memoStep step c₁) q n l ≤
                1 * success (memoStep step c₁) q n l :=
              mul_le_mul_of_nonneg_right (q.le_one x) hl_nn
            _ = success (memoStep step c₁) q n l := one_mul _
            _ ≤ success (memoStep step c₂) q n l := ih l
        · -- l newly cached in c₂
          have hl0 : success (memoStep step c₁) q n l = 0 := by
            have := ih l
            rw [hsound₂.memo_success_eq_zero hq hc2l n] at this
            exact le_antisymm this hl_nn
          simp only [memoStep, hs, hc1l, hc1r, hc2l, hc2r, success, hl0, mul_zero, zero_add]
          calc
            (1 - q.left x) * success (memoStep step c₁) q n r ≤
                1 * success (memoStep step c₁) q n r :=
              mul_le_mul_of_nonneg_right (by linarith [q.nonneg x]) hr_nn
            _ = success (memoStep step c₁) q n r := one_mul _
            _ ≤ success (memoStep step c₂) q n r := ih r
        · -- both newly cached in c₂
          have hl0 : success (memoStep step c₁) q n l = 0 := by
            have := ih l
            rw [hsound₂.memo_success_eq_zero hq hc2l n] at this
            exact le_antisymm this hl_nn
          have hr0 : success (memoStep step c₁) q n r = 0 := by
            have := ih r
            rw [hsound₂.memo_success_eq_zero hq hc2r n] at this
            exact le_antisymm this hr_nn
          simp [memoStep, hs, hc1l, hc1r, hc2l, hc2r, success, hl0, hr0]
      · -- r cached in c₁, hence in c₂
        have hc2r : c₂ r = true := hsub r hc1r
        cases hc2l : c₂ l
        · simp only [memoStep, hs, hc1l, hc1r, hc2l, hc2r, success]
          exact ih l
        · have hl0 : success (memoStep step c₁) q n l = 0 := by
            have := ih l
            rw [hsound₂.memo_success_eq_zero hq hc2l n] at this
            exact le_antisymm this hl_nn
          simp [memoStep, hs, hc1l, hc1r, hc2l, hc2r, success, hl0]
      · -- l cached in c₁, hence in c₂
        have hc2l : c₂ l = true := hsub l hc1l
        cases hc2r : c₂ r
        · simp only [memoStep, hs, hc1l, hc1r, hc2l, hc2r, success]
          exact ih r
        · have hr0 : success (memoStep step c₁) q n r = 0 := by
            have := ih r
            rw [hsound₂.memo_success_eq_zero hq hc2r n] at this
            exact le_antisymm this hr_nn
          simp [memoStep, hs, hc1l, hc1r, hc2l, hc2r, success, hr0]
      · -- both cached in c₁, hence both cached in c₂
        have hc2l : c₂ l = true := hsub l hc1l
        have hc2r : c₂ r = true := hsub r hc1r
        simp [memoStep, hs, hc1l, hc1r, hc2l, hc2r, success]

/-- Any sound (even bounded-memory / evicting) cache never reduces `success`
below the uncached baseline. -/
theorem success_le_memoStep {step : σ → Step σ} {q : Oracle σ} (hq : q.FullSupport)
    {cached : σ → Bool} (hsound : SoundCache step q cached) (fuel : Nat) (x : σ) :
    success step q fuel x ≤ success (memoStep step cached) q fuel x := by
  have hbase : memoStep step (fun _ => false) = step := by
    funext z
    cases hs : step z <;> simp [memoStep, hs]
  have h := success_memoStep_mono hq (c₁ := fun _ => false) (c₂ := cached)
    (fun _ h => by simp at h) hsound fuel x
  rwa [hbase] at h

/-- Any sequence of sound bounded-memory caches achieves `adaptiveAttempts` at
most the uncached baseline. -/
theorem adaptiveAttempts_memo_le_baseline {step : σ → Step σ} {q : Oracle σ}
    (hq : q.FullSupport) (caches : Nat → σ → Bool)
    (hsound : ∀ j, SoundCache step q (caches j)) (fuel : Nat) (x : σ) :
    adaptiveAttempts (fun j => success (memoStep step (caches j)) q fuel x) ≤
      adaptiveAttempts (fun _ => success step q fuel x) :=
  adaptiveAttempts_le
    (fun j => (success_bounds (memoStep step (caches j)) q fuel x).2)
    (fun j => success_le_memoStep hq (hsound j) fuel x)

/-- **Surviving-path calibration under sound conflict accumulation:**
Every winning path `ds` of the uncached machine survives under any sound cache
as a winning path `ds'` of `memoStep step cached` in the exact same fuel `n`,
with *at most* as many unmasked decisions (`ds'.length ≤ ds.length`) and
monotonically non-decreasing probability (`pathMass ds ≤ pathMass ds'`). -/
theorem Winning.memo_survives {step : σ → Step σ} {q : Oracle σ} (hq : q.FullSupport)
    {cached : σ → Bool} (hsound : SoundCache step q cached)
    {x : σ} {n : Nat} {ds : List (Bool × ℝ)} (hw : Winning step q x n ds) :
    ∃ ds', Winning (memoStep step cached) q x n ds' ∧
      ds'.length ≤ ds.length ∧ pathMass ds ≤ pathMass ds' := by
  induction hw with
  | accept h =>
    exact ⟨[], .accept (by simp [memoStep, h]), le_rfl, le_rfl⟩
  | forced h _ ih =>
    obtain ⟨ds', hw', hlen, hmass⟩ := ih
    exact ⟨ds', .forced (by simp [memoStep, h]) hw', hlen, hmass⟩
  | @left x l r n ds h tail ih =>
    obtain ⟨ds', hw', hlen, hmass⟩ := ih
    have hl_false : cached l = false := hsound.not_cached_of_winning hq tail
    cases hr_c : cached r with
    | false =>
      refine ⟨(false, q.left x) :: ds',
        .left (r := r) (by simp [memoStep, h, hl_false, hr_c]) hw',
        Nat.succ_le_succ hlen, ?_⟩
      simp only [pathMass, List.map_cons, List.prod_cons]
      exact mul_le_mul_of_nonneg_left hmass (q.nonneg x)
    | true =>
      refine ⟨ds', .forced (by simp [memoStep, h, hl_false, hr_c]) hw',
        hlen.trans (Nat.le_succ _), ?_⟩
      simp only [pathMass, List.map_cons, List.prod_cons]
      calc
        q.left x * pathMass ds ≤ 1 * pathMass ds :=
          mul_le_mul_of_nonneg_right (q.le_one x) (tail.mass_pos hq).le
        _ = pathMass ds := one_mul _
        _ ≤ pathMass ds' := hmass
  | @right x l r n ds h tail ih =>
    obtain ⟨ds', hw', hlen, hmass⟩ := ih
    have hr_false : cached r = false := hsound.not_cached_of_winning hq tail
    cases hl_c : cached l with
    | false =>
      refine ⟨(true, 1 - q.left x) :: ds',
        .right (l := l) (by simp [memoStep, h, hl_c, hr_false]) hw',
        Nat.succ_le_succ hlen, ?_⟩
      simp only [pathMass, List.map_cons, List.prod_cons]
      exact mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr (q.le_one x))
    | true =>
      refine ⟨ds', .forced (by simp [memoStep, h, hl_c, hr_false]) hw',
        hlen.trans (Nat.le_succ _), ?_⟩
      simp only [pathMass, List.map_cons, List.prod_cons]
      calc
        (1 - q.left x) * pathMass ds ≤ 1 * pathMass ds :=
          mul_le_mul_of_nonneg_right (by linarith [q.nonneg x]) (tail.mass_pos hq).le
        _ = pathMass ds := one_mul _
        _ ≤ pathMass ds' := hmass

/-- **Oracle-imperfection calibration bound on surviving paths:**
Suppose an imperfect oracle `q'` satisfies a per-decision multiplicative
calibration lower bound `c * q.left x ≤ q'.left x` and
`c * (1 - q.left x) ≤ 1 - q'.left x` (`0 ≤ c ≤ 1`) relative to an ideal
full-support oracle `q`. Then along any surviving winning path `ds` of
`memoStep step cached` (with `k = ds.length` unmasked decisions), `q'`
preserves path mass within a factor `c ^ ds.length` — and because sound `BOT`
masking reduces `ds.length`, it strictly tightens this calibration bound. -/
theorem Winning.imperfect_oracle_calibration {step : σ → Step σ} {q q' : Oracle σ}
    (hq : q.FullSupport) {c : ℝ} (hc0 : 0 ≤ c)
    (hcal : ∀ x, c * q.left x ≤ q'.left x ∧ c * (1 - q.left x) ≤ 1 - q'.left x)
    {x : σ} {n : Nat} {ds : List (Bool × ℝ)} (hw : Winning step q x n ds) :
    ∃ ds', Winning step q' x n ds' ∧ ds'.length = ds.length ∧
      c ^ ds.length * pathMass ds ≤ pathMass ds' := by
  induction hw with
  | accept h =>
    exact ⟨[], .accept h, rfl, by simp [pathMass]⟩
  | forced h _ ih =>
    obtain ⟨ds', hw', hlen, hmass⟩ := ih
    exact ⟨ds', .forced h hw', hlen, hmass⟩
  | @left x l r n ds h tail ih =>
    obtain ⟨ds', hw', hlen, hmass⟩ := ih
    refine ⟨(false, q'.left x) :: ds', .left h hw', congrArg Nat.succ hlen, ?_⟩
    simp only [pathMass, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    calc
      c * c ^ ds.length * (q.left x * pathMass ds) =
          (c * q.left x) * (c ^ ds.length * pathMass ds) := by ring
      _ ≤ q'.left x * pathMass ds' :=
        mul_le_mul (hcal x).1 hmass
          (mul_nonneg (pow_nonneg hc0 _) (tail.mass_pos hq).le) (q'.nonneg x)
  | @right x l r n ds h tail ih =>
    obtain ⟨ds', hw', hlen, hmass⟩ := ih
    refine ⟨(true, 1 - q'.left x) :: ds', .right h hw', congrArg Nat.succ hlen, ?_⟩
    simp only [pathMass, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    calc
      c * c ^ ds.length * ((1 - q.left x) * pathMass ds) =
          (c * (1 - q.left x)) * (c ^ ds.length * pathMass ds) := by ring
      _ ≤ (1 - q'.left x) * pathMass ds' :=
        mul_le_mul (hcal x).2 hmass
          (mul_nonneg (pow_nonneg hc0 _) (tail.mass_pos hq).le) (sub_nonneg.mpr (q'.le_one x))

/-- Combined calibration theorem: under a sound `BOT` cache and an imperfect
oracle `q'` with per-decision factor `c ∈ [0, 1]`, every winning path `ds` of
the ideal uncached machine survives under `(memoStep step cached, q')` with
path mass at least `c ^ ds.length * pathMass ds` (and in fact at least
`c ^ k * pathMass ds` for the masked decision count `k ≤ ds.length`). -/
theorem Winning.memo_imperfect_calibration {step : σ → Step σ} {q q' : Oracle σ}
    (hq : q.FullSupport) {cached : σ → Bool} (hsound : SoundCache step q cached)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hcal : ∀ x, c * q.left x ≤ q'.left x ∧ c * (1 - q.left x) ≤ 1 - q'.left x)
    {x : σ} {n : Nat} {ds : List (Bool × ℝ)} (hw : Winning step q x n ds) :
    ∃ ds', Winning (memoStep step cached) q' x n ds' ∧
      ds'.length ≤ ds.length ∧
      c ^ ds'.length * pathMass ds ≤ pathMass ds' ∧
      c ^ ds.length * pathMass ds ≤ pathMass ds' := by
  obtain ⟨ds₁, hw₁, hlen₁, hmass₁⟩ := hw.memo_survives hq hsound
  obtain ⟨ds₂, hw₂, hlen₂, hmass₂⟩ := hw₁.imperfect_oracle_calibration hq hc0 hcal
  have hlen : ds₂.length ≤ ds.length := hlen₂.trans_le hlen₁
  have h1 : c ^ ds₂.length * pathMass ds ≤ pathMass ds₂ := by
    rw [hlen₂]
    exact (mul_le_mul_of_nonneg_left hmass₁ (pow_nonneg hc0 _)).trans hmass₂
  have h2 : c ^ ds.length * pathMass ds ≤ c ^ ds₂.length * pathMass ds :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc1 hlen) (hw.mass_pos hq).le
  exact ⟨ds₂, hw₂, hlen, h1, h2.trans h1⟩

end Hstar.Angelic
