module

public import Hstar.EGraph.MissRate
public import Hstar.EGraph.Compression

/-!
# Expected application storage from repeated program queries

Independent queries can each require many dependent entries. A key is
charged only once, even across repeated queries or different spellings.
-/

@[expose] public section
noncomputable section
namespace Hstar.EGraph.Occupancy

open Hstar.Diffusion.Quadratic Filter Topology

variable {Q X : Type} [DecidableEq X]

def retained (emit : Q → Finset X) : List Q → Finset X
  | [] => ∅
  | q :: qs => emit q ∪ retained emit qs

/-- Probability that one query leaves this key untouched. -/
def miss (p : Law Q) (emit : Q → Finset X) (a : X) :=
  p.expect fun q => if a ∈ emit q then (0 : ℝ) else 1

theorem miss_bounds (p : Law Q) (emit : Q → Finset X) (a : X) :
    miss p emit a ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact (p.expect_const 0).symm.le.trans (p.mono fun q => by split <;> simp)
  · exact (p.mono (g := fun _ => 1) (fun q => by split <;> simp)).trans (p.expect_const 1).le

theorem absent (p : Law Q) (emit : Q → Finset X) (a : X) (n : Nat) :
    expectStream p n (fun qs => if a ∈ retained emit qs then 0 else 1) =
      miss p emit a ^ n := by
  induction n with
  | zero => simp [expectStream, retained]
  | succ n ih =>
    rw [expectStream, pow_succ]
    have h (q : Q) :
        expectStream p n (fun qs => if a ∈ retained emit (q :: qs) then 0 else 1) =
          (if a ∈ emit q then 0 else 1) * miss p emit a ^ n := by
      by_cases ha : a ∈ emit q <;> simp [retained, ha, expectStream_const, ih]
    simp only [h]
    obtain ⟨s, hs⟩ := p.finite_sum
    unfold miss
    rw [hs s (by rfl), hs s (by rfl), mul_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem present (p : Law Q) (emit : Q → Finset X) (a : X) (n : Nat) :
    expectStream p n (fun qs => if a ∈ retained emit qs then 1 else 0) =
      1 - miss p emit a ^ n := by
  rw [eq_sub_iff_add_eq, ← absent, ← expectStream_add]
  have h (qs : List Q) : (if a ∈ retained emit qs then (1 : ℝ) else 0) +
      (if a ∈ retained emit qs then 0 else 1) = 1 := by split <;> simp
  simp only [h, expectStream_const]

theorem expected (p : Law Q) (emit : Q → Finset X) (s : Finset X) (n : Nat) :
    expectStream p n (fun qs => ((s ∩ retained emit qs).card : ℝ)) =
      ∑ a ∈ s, (1 - miss p emit a ^ n) := by
  induction s using Finset.induction_on with
  | empty => simp [expectStream_const]
  | @insert a s ha ih =>
    have h (qs : List Q) : (((insert a s) ∩ retained emit qs).card : ℝ) =
        (if a ∈ retained emit qs then 1 else 0) + ((s ∩ retained emit qs).card : ℝ) := by
      by_cases he : a ∈ retained emit qs
      · rw [Finset.insert_inter_of_mem he, Finset.card_insert_of_notMem (by simp [ha])]
        simp [he, add_comm]
      · rw [Finset.insert_inter_of_notMem he]
        simp [he]
    simp only [h, expectStream_add, present, ih, Finset.sum_insert ha]

/-- For independent queries with law p, each newly cached class contributes
its fallback cost times the probability that it is queried at least once.
The expected total cost difference includes the build and lookup increments. -/
theorem expected_hybrid_upgrade_cost_sub (p : Law Q) (equiv : Q → X)
    {cached₁ cached₂ : Finset X} (hcache : cached₁ ⊆ cached₂)
    (B₁ B₂ c₁ c₂ W : ℝ) (n : ℕ) :
    expectStream p n (fun qs =>
      B₂ + hybridRunCost equiv cached₂ c₂ W qs - (B₁ + hybridRunCost equiv cached₁ c₁ W qs)) =
      B₂ - B₁ + (n : ℝ) * (c₂ - c₁) -
        (∑ a ∈ cached₂ \ cached₁, (1 - miss p (fun q => {equiv q}) a ^ n)) * W := by
  let emit (q : Q) : Finset X := {equiv q}
  let extra := cached₂ \ cached₁
  have hret (qs : List Q) : retained emit qs = (qs.map equiv).toFinset := by
    induction qs with
    | nil => rfl
    | cons q qs ih => simp [retained, emit, ih]
  let cost (qs : List Q) :=
    B₂ + hybridRunCost equiv cached₂ c₂ W qs - (B₁ + hybridRunCost equiv cached₁ c₁ W qs)
  let delta (qs : List Q) :=
    (B₂ - B₁ + (n : ℝ) * (c₂ - c₁)) + ((extra ∩ retained emit qs).card : ℝ) * (-W)
  have heq (qs : List Q) (hlen : qs.length = n) : cost qs = delta qs := by
    simp only [cost, delta, extra, hret, hybrid_upgrade_cost_sub equiv hcache, hlen,
      mul_neg, sub_eq_add_neg, Finset.inter_comm]
  change expectStream p n cost = _
  rw [le_antisymm (expectStream_mono p (fun qs h => (heq qs h).le))
    (expectStream_mono p (fun qs h => (heq qs h).ge))]
  unfold delta
  rw [expectStream_add, expectStream_const, expectStream_mul_const, expected, mul_neg, ← sub_eq_add_neg]

open Compression

abbrev Work := Finset (Term × Term)

def keys (key : Term → X) (w : Work) := w.image (Prod.map key key)

theorem retained_keys (key : Term → X) (emit : Q → Work) (qs : List Q) :
    retained (fun q => keys key (emit q)) qs = keys key (retained emit qs) := by
  induction qs with
  | nil => simp [retained, keys]
  | cons q qs ih => rw [retained, ih, retained]; exact (Finset.image_union _ _).symm

theorem retained_subset {emit : Q → Work} {w : Work} (hw : ∀ q, emit q ⊆ w)
    (qs : List Q) : retained emit qs ⊆ w := by
  induction qs with
  | nil => simp [retained]
  | cons q qs ih => exact Finset.union_subset (hw q) ih

theorem expected_nodes (p : Law Q) (key : Term → X) (emit : Q → Work)
    (w : Work) (hw : ∀ q, emit q ⊆ w) (names n : Nat) :
    expectStream p n (fun qs => (nodes names (retained emit qs) key : ℝ)) =
      names + ∑ a ∈ keys key w, (1 - miss p (fun q => keys key (emit q)) a ^ n) := by
  have eq (qs : List Q) : keys key w ∩ retained (fun q => keys key (emit q)) qs =
      keys key (retained emit qs) := by
    rw [retained_keys]
    exact Finset.inter_eq_right.mpr (Finset.image_mono _ (retained_subset hw qs))
  rw [← expected]
  simp only [eq, nodes, Nat.cast_add, expectStream_add, expectStream_const]
  rfl

/-- The expected number of absent entries is at most a geometric tail
controlled by the least frequently requested key. -/
theorem deficit (p : Law Q) (key : Term → X) (emit : Q → Work)
    (w : Work) (hw : ∀ q, emit q ⊆ w) (names n : Nat) (r : ℝ)
    (h : ∀ a ∈ keys key w, miss p (fun q => keys key (emit q)) a ≤ r) :
    (nodes names w key : ℝ) -
      expectStream p n (fun qs => (nodes names (retained emit qs) key : ℝ)) ≤
        (keys key w).card * r ^ n := by
  rw [expected_nodes p key emit w hw, Finset.sum_sub_distrib]
  have hb := Finset.sum_le_sum (s := keys key w) fun a ha =>
    pow_le_pow_left₀ (miss_bounds p (fun q => keys key (emit q)) a).1 (h a ha) n
  simp only [Finset.sum_const, nsmul_eq_mul] at hb ⊢
  unfold nodes keys at *
  push_cast
  linarith

theorem limit_nodes (p : Law Q) (key : Term → X) (emit : Q → Work)
    (w : Work) (hw : ∀ q, emit q ⊆ w) (names : Nat)
    (h : ∀ a ∈ keys key w, miss p (fun q => keys key (emit q)) a < 1) :
    Tendsto (fun n => expectStream p n (fun qs => (nodes names (retained emit qs) key : ℝ)))
      atTop (𝓝 (nodes names w key : ℝ)) := by
  simp only [expected_nodes p key emit w hw]
  have ht := tendsto_finsetSum (keys key w) fun a ha =>
    tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (miss_bounds p (fun q => keys key (emit q)) a).1 (h a ha))
  simpa [nodes, keys] using ht.const_add (names : ℝ)

theorem nodes_subset {s w : Work} (hs : s ⊆ w) (key : Term → X) (names : Nat) :
    nodes names s key ≤ nodes names w key :=
  Nat.add_le_add_left (Finset.card_le_card (Finset.image_mono _ hs)) _

/-- Any bad event requiring a deficit of at least d entries has small probability. -/
theorem rare (p : Law Q) (key : Term → X) (emit : Q → Work)
    (w : Work) (hw : ∀ q, emit q ⊆ w) (names n d : Nat) (r : ℝ)
    (h : ∀ a ∈ keys key w, miss p (fun q => keys key (emit q)) a ≤ r)
    (bad : Work → Prop) [DecidablePred bad]
    (loss : ∀ s ⊆ w, bad s → nodes names s key + d ≤ nodes names w key) :
    expectStream p n (fun qs => if bad (retained emit qs) then 1 else 0) * d ≤
      (keys key w).card * r ^ n := by
  refine le_trans ?_ (deficit p key emit w hw names n r h)
  rw [le_sub_iff_add_le, ← expectStream_mul_const, ← expectStream_add]
  refine le_trans ?_ (expectStream_const p n (nodes names w key)).le
  apply expectStream_mono
  intro qs _
  have hs := retained_subset hw qs
  split
  · next hb =>
    rw [one_mul, add_comm]
    exact_mod_cast loss _ hs hb
  · rw [zero_mul, zero_add]
    exact_mod_cast nodes_subset hs key names

open scoped Classical in
/-- Only the semantic keys need coverage to transfer a successful full-table
test. The integer margin d can be larger than one when the test has slack. -/
theorem ten_percent_risk (p : Law Q) (key : Term → X) (emit : Q → Work)
    (w : Work) (hw : ∀ q, emit q ⊆ w) (names n d : Nat) (r : ℝ)
    (h : ∀ a ∈ keys denoteTerm w, miss p (fun q => keys denoteTerm (emit q)) a ≤ r)
    (check : 10 * nodes names w key + 11 * d ≤ 11 * optimal names w + 11) :
    expectStream p n (fun qs =>
      if 10 * nodes names (retained emit qs) key > 11 * optimal names (retained emit qs)
      then 1 else 0) * d ≤ (keys denoteTerm w).card * r ^ n := by
  apply rare p denoteTerm emit w hw names n d r h
    (fun s => 10 * nodes names s key > 11 * optimal names s)
  intro s hs hb
  have := nodes_subset hs key names
  unfold optimal at *
  omega

/-- Conversely, if the full table fails, apparent success requires missing
stored keys. This direction needs no semantic probabilities. -/
theorem false_pass_risk (p : Law Q) (key : Term → X) (emit : Q → Work)
    (w : Work) (hw : ∀ q, emit q ⊆ w) (names n d : Nat) (r : ℝ)
    (h : ∀ a ∈ keys key w, miss p (fun q => keys key (emit q)) a ≤ r)
    (fail : 11 * optimal names w + 10 * d < 10 * nodes names w key + 10) :
    expectStream p n (fun qs =>
      if 10 * nodes names (retained emit qs) key ≤ 11 * optimal names (retained emit qs)
      then 1 else 0) * d ≤ (keys key w).card * r ^ n := by
  classical
  apply rare p key emit w hw names n d r h
    (fun s => 10 * nodes names s key ≤ 11 * optimal names s)
  intro s hs hb
  have := nodes_subset hs denoteTerm names
  unfold optimal at *
  omega

end Hstar.EGraph.Occupancy
