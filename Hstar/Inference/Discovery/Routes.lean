module

public import Hstar.Inference.Discovery.Coverage

/-!
# Discovery by a global draw followed by local moves

The state space need not be finite. Every route only uses a finite list of
certified edge probabilities. Choices outside the route may be adaptive.
-/

@[expose] public section

open MeasureTheory

namespace Hstar.Inference.Discovery

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → I} {g : I → ℝ} {K : I → I → ℝ} {a : ℝ}

/-- Events determined by the first n draws. -/
def Past (X : ℕ → Ω → I) (n : ℕ) (A : Set Ω) : Prop :=
  ∀ ω ω', (∀ k < n, X k ω = X k ω') → ω ∈ A → ω' ∈ A

/-- Floors on joint probabilities avoid conditioning on null histories.
For a fixed Markov mixture these follow from its transition law. -/
structure Explorer (μ : Measure Ω) (X : ℕ → Ω → I) (a : ℝ)
    (g : I → ℝ) (K : I → I → ℝ) : Prop where
  prob : a ∈ Set.Icc (0 : ℝ) 1
  measurable : ∀ i n, MeasurableSet {ω | X n ω ≠ i}
  globalFloor : ∀ n A, Past X n A → ∀ i,
    a * g i * μ.real A ≤ μ.real (A ∩ {ω | X n ω = i})
  localFloor : ∀ n A, Past X (n + 1) A → ∀ i, (∀ ω ∈ A, X n ω = i) → ∀ j,
    (1 - a) * K i j * μ.real A ≤ μ.real (A ∩ {ω | X (n + 1) ω = j})

/-- A witness for reaching i via a global draw and d edges. Its weight
excludes the probabilities of selecting global or local moves. -/
inductive Route (g : I → ℝ) (K : I → I → ℝ) : ℕ → I → ℝ → Prop
  | start (i : I) : Route g K 0 i (g i)
  | edge {d : ℕ} {i : I} {p : ℝ} (h : Route g K d i p) (j : I) (pos : 0 ≤ K i j) :
      Route g K (d + 1) j (p * K i j)

/-- Uniform block success certificate from a route, valid after every history. -/
theorem Explorer.follow (e : Explorer μ X a g K) {d : ℕ} {i : I} {p : ℝ}
    (route : Route g K d i p) (n : ℕ) (A : Set Ω) (hA : Past X n A) :
    a * (1 - a) ^ d * p * μ.real A ≤ μ.real (A ∩ {ω | X (n + d) ω = i}) := by
  induction route with
  | start i => simpa using e.globalFloor n A hA i
  | @edge d i p h j pos ih =>
    let B := A ∩ {ω | X (n + d) ω = i}
    have past : Past X (n + d + 1) B := by
      intro ω ω' agree hw
      exact ⟨hA ω ω' (fun k hk => agree k (by omega)) hw.1,
        (agree (n + d) (by omega)).symm.trans hw.2⟩
    have step := e.localFloor (n + d) B past i (fun _ h => h.2) j
    have hmul := mul_le_mul_of_nonneg_left ih (mul_nonneg (sub_nonneg.mpr e.prob.2) pos)
    refine le_trans ?_ ((hmul.trans step).trans (measureReal_mono ?_ (measure_ne_top _ _)))
    · rw [pow_succ]; exact le_of_eq (by ring)
    · exact fun _ h => ⟨h.1.1, h.2⟩

variable [DecidableEq I]

omit [IsProbabilityMeasure μ] in
private theorem seen_meas (e : Explorer μ X a g K) (n : ℕ) (i : I) :
    MeasurableSet {ω | i ∉ seen X n ω} := by
  have eq : {ω | i ∉ seen X n ω} = ⋂ k ∈ Finset.range n, {ω | X k ω ≠ i} := by
    ext ω
    simp [seen]
  rw [eq]
  exact MeasurableSet.biInter (Finset.range n).countable_toSet fun k _ => e.measurable i k

omit [MeasurableSpace Ω] in
theorem seen_grows (X : ℕ → Ω → I) (ω : Ω) : Monotone fun n => seen X n ω :=
  fun _ _ h => Finset.image_mono _ (Finset.range_mono h)

/-- A route of length d needs a block of d+1 draws. -/
theorem Explorer.block (e : Explorer μ X a g K) {d : ℕ} {i : I} {p : ℝ}
    (route : Route g K d i p) (n : ℕ) :
    μ.real {ω | i ∉ seen X (n + d + 1) ω} ≤
      (1 - a * (1 - a) ^ d * p) * μ.real {ω | i ∉ seen X n ω} := by
  let A := {ω | i ∉ seen X n ω}
  let B := {ω | i ∉ seen X (n + d + 1) ω}
  have past : Past X n A := by
    intro ω ω' agree h
    have eq : seen X n ω = seen X n ω' :=
      Finset.image_congr fun k hk => agree k (Finset.mem_range.mp hk)
    exact fun hi => h (eq.symm ▸ hi)
  have sub : B ⊆ A := fun ω h hi => h (seen_grows X ω (by omega : n ≤ n + d + 1) hi)
  have inc : A ∩ {ω | X (n + d) ω = i} ⊆ A \ B := by
    rintro ω ⟨ha, hi⟩
    exact ⟨ha, fun hb => hb (Finset.mem_image.mpr ⟨n + d, Finset.mem_range.mpr (by omega), hi⟩)⟩
  have h := (e.follow route n A past).trans (measureReal_mono inc (measure_ne_top _ _))
  rw [measureReal_sdiff sub (seen_meas e _ _)] at h
  change μ.real B ≤ _ * μ.real A
  linarith


/-- Per-point bounds allow different path lengths in the same cache. -/
theorem Explorer.miss (e : Explorer μ X a g K) {d : ℕ} {i : I} {p : ℝ}
    (route : Route g K d i p) (hp : p ≤ 1) (n : ℕ) :
    μ.real {ω | i ∉ seen X n ω} ≤ (1 - a * (1 - a) ^ d * p) ^ (n / (d + 1)) := by
  have ha := e.prob
  have c := sub_nonneg.mpr ha.2
  have hc : a * (1 - a) ^ d * p ≤ 1 :=
    (mul_le_of_le_one_right (mul_nonneg ha.1 (pow_nonneg c _)) hp).trans
      ((mul_le_of_le_one_right ha.1 (pow_le_one₀ c (sub_le_self _ ha.1))).trans ha.2)
  have aux (k : ℕ) : μ.real {ω | i ∉ seen X (k * (d + 1)) ω} ≤
      (1 - a * (1 - a) ^ d * p) ^ k := by
    induction k with
    | zero => rw [pow_zero]; exact measureReal_le_one
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ']
      exact (e.block route _).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hc))
  exact (measureReal_mono (s₁ := {ω | i ∉ seen X n ω}) (fun ω h hi => h (seen_grows X ω (Nat.div_mul_le_self n (d + 1)) hi))
    (measure_ne_top _ _)).trans (aux _)

/-- Different core points can have different routes. All other points
are charged at their full weight. The bound remains valid on an infinite
ambient space. -/
theorem Explorer.coverage [Countable I] (e : Explorer μ X a g K)
    {w : I → ℝ} (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    (core : Finset I) (d : I → ℕ) (p : I → ℝ)
    (routes : ∀ i ∈ core, Route g K (d i) i (p i)) (hp : ∀ i ∈ core, p i ≤ 1) (n : ℕ) :
    (∫ ω, missing w (seen X n ω) ∂μ) ≤ missing w core +
      ∑ i ∈ core, w i * (1 - a * (1 - a) ^ d i * p i) ^ (n / (d i + 1)) := by
  let v (i : I) := w i * μ.real {ω | i ∉ seen X n ω}
  have le (i : I) : v i ≤ w i := mul_le_of_le_one_right (pw i) measureReal_le_one
  have sv : Summable v := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (pw i) measureReal_nonneg) le hw
  rw [expected_missing hw pw _ (seen_meas e n)]
  calc
    _ = missing v core + ∑ i ∈ core, v i := (sub_add_cancel _ _).symm
    _ ≤ _ := add_le_add (missing_mono hw sv le core) (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (e.miss (routes i hi) (hp i hi) n) (pw i))

/-- Tune the mixture for one route length. This maximizes the probability
of the required sequence of branch choices, holding the two kernels fixed. -/
theorem optimal_refresh (d : ℕ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    let b : ℝ := 1 / (d + 1 : ℝ)
    a * (1 - a) ^ d ≤ b * (1 - b) ^ d := by
  intro b
  have hd : 0 < (d : ℝ) + 1 := by positivity
  have hb : 0 < b := one_div_pos.mpr hd
  have be : b * (d + 1 : ℝ) = 1 := one_div_mul_cancel hd.ne'
  have bl : b ≤ 1 := (div_le_one hd).mpr (by simp)
  rcases ha.2.eq_or_lt with h | h
  · subst a
    cases d with
    | zero => simp [b]
    | succ d =>
      rw [sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero]
      exact mul_nonneg hb.le (pow_nonneg (sub_nonneg.mpr bl) _)
  have pos := sub_pos.mpr h
  let z := (1 - b) / (1 - a)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr bl) pos.le
  have bern := one_add_mul_le_pow (show -2 ≤ z - 1 by linarith) d
  rw [show 1 + (z - 1) = z by ring] at bern
  have le : a ≤ b * (1 + (d : ℝ) * (z - 1)) := by
    have eq : z * (1 - a) = 1 - b := div_mul_cancel₀ _ pos.ne'
    apply le_of_mul_le_mul_right _ pos
    calc
      _ ≤ a * (1 - a) + (a - b) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = b * (1 + (d : ℝ) * (z - 1)) * (1 - a) := by
        have e : b * (d : ℝ) = 1 - b := by linarith
        linear_combination (1 - a - (1 - b)) * e - b * d * eq
  have hh := le.trans (mul_le_mul_of_nonneg_left bern hb.le)
  unfold z at hh
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos pos d)] at hh
  exact hh

end Hstar.Inference.Discovery
