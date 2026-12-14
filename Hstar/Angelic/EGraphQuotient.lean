module

public import Hstar.Angelic.Committor
public import Hstar.Angelic.ConflictCalibration
public import Hstar.Diffusion.LevinCoding

/-!
# Angelic search modulo certified equalities

A bottom certificate concerns all argument stacks. A rejection on just one
stack is insufficient. Only the sound direction of an equality test is needed,
so partial equivalences and incomplete tables are allowed.
-/

@[expose] public section

namespace Hstar.Angelic

open Observation

/-- May-convergence asks for positive eventual probability on some finite
stack of TOP probes. TOP is the greatest behavior. -/
def MayWin (q : Oracle Config) (t : Code) : Prop :=
  ∃ k, 0 < committor headStep q (t, List.replicate k .top)

theorem mayWin_iff {q : Oracle Config} (hq : q.FullSupport) (t : Code) :
    MayWin q t ↔ Behavior.ofCode t ≠ ⊥ := by
  simp only [MayWin, committor_pos_iff, exists_success_pos_iff_nonbottom q hq]

/-- Each identity wrapper costs two additional head inspections. -/
def delay : ℕ → Code
  | 0 => .top
  | n + 1 => .app .ident (delay n)

theorem delay_deadline (q : Oracle Config) (n : ℕ) :
    Behavior.ofCode (delay n) = Behavior.ofCode .top ∧
    ∀ fuel, success headStep q fuel (delay n, []) = if 2 * n < fuel then 1 else 0 := by
  induction n with
  | zero =>
    refine ⟨rfl, fun fuel => ?_⟩
    cases fuel <;> simp [success, headStep, delay]
  | succ n ih =>
    constructor
    · change Behavior.app (Behavior.ofCode .ident) (Behavior.ofCode (delay n)) = _
      rw [Behavior.primitive_i_eq, Behavior.identity_apply, ih.1]
    · rintro (_ | _ | fuel)
      · simp [success]
      · simp [delay, success, headStep]
      · change success headStep q fuel (delay n, []) = _
        rw [ih.2]
        split_ifs <;> first | rfl | omega

/-- Close a table of bottom heads under a supplied relation. -/
noncomputable def classCache (E : Code → Code → Prop) (table : Set Code) (x : Config) : Bool :=
  open scoped Classical in decide (∃ t ∈ table, E x.1 t)

theorem classCache_sound {E : Code → Code → Prop} {table : Set Code}
    (he : ∀ u t, E u t → Behavior.ofCode u = Behavior.ofCode t)
    (ht : ∀ t ∈ table, Behavior.ofCode t = ⊥)
    {q : Oracle Config} (hq : q.FullSupport) :
    SoundCache headStep q (classCache E table) := by
  intro x hx n
  simp only [classCache, decide_eq_true_eq] at hx
  obtain ⟨t, ht', h⟩ := hx
  refine le_antisymm (le_of_not_gt fun hp => ?_) (success_bounds _ _ _ _).1
  obtain ⟨_, _, hw⟩ := (success_pos_iff_within q hq n x).mp hp
  exact (equiv_bot_iff x.1).mp (Behavior.equiv_of_eq ((he _ _ h).trans (ht t ht')))
    ⟨_, hw.succeeds.top_stack⟩

theorem classCache_growth {E F : Code → Code → Prop} {s t : Set Code}
    (hef : ∀ x y, E x y → F x y) (hst : s ⊆ t)
    (hf : ∀ x y, F x y → Behavior.ofCode x = Behavior.ofCode y)
    (ht : ∀ y ∈ t, Behavior.ofCode y = ⊥)
    {q : Oracle Config} (hq : q.FullSupport) (fuel : ℕ) (x : Config) :
    success (memoStep headStep (classCache E s)) q fuel x ≤
      success (memoStep headStep (classCache F t)) q fuel x := by
  apply success_memoStep_mono hq _ (classCache_sound hf ht hq)
  simp only [classCache, decide_eq_true_eq]
  rintro z ⟨y, hy, h⟩
  exact ⟨y, hst hy, hef _ _ h⟩

/-- The numerical committor itself can change even at infinite fuel. -/
theorem join_committor {q : Oracle Config} (hq : q.FullSupport) :
    Behavior.ofCode (.join .top .bot) = Behavior.ofCode .top ∧
    committor headStep q (.join .top .bot, []) < committor headStep q (.top, []) := by
  refine ⟨sup_bot_eq (Behavior.ofCode .top), ?_⟩
  have ht : committor headStep q (.top, []) = 1 := committor_eq _ _ _
  have hb : committor headStep q (.bot, []) = 0 := committor_eq _ _ _
  rw [committor_eq]
  change committor headStep q (.app .j .top, [.bot]) < _
  rw [committor_eq]
  change committor headStep q (.j, [.top, .bot]) < _
  rw [committor_eq]
  change q.left (.j, [.top, .bot]) * committor headStep q (.top, []) +
    (1 - q.left (.j, [.top, .bot])) * committor headStep q (.bot, []) < _
  rw [ht, hb, mul_one, mul_zero, add_zero]
  exact (hq _).2

namespace Spine

/-- K discards the payload. -/
def dead (u : Code) : Code := .app (.app .k .bot) u

theorem dead_bottom (u : Code) : Behavior.ofCode (dead u) = ⊥ := by
  exact Behavior.k_apply (Behavior.ofCode .bot) (Behavior.ofCode u)

theorem dead_refutes (u : Code) : Refutes headStep (dead u, []) 4 :=
  .forced rfl (.forced rfl (.forced rfl (.reject rfl)))

/-- One dead alternative per payload, followed by a single success. -/
def query : List Code → Code
  | [] => .top
  | u :: us => .join (dead u) (query us)

/-- Cache precisely the selected payloads under the dead wrapper. -/
def mask (p : Code → Bool) : Config → Bool
  | (.app (.app .k .bot) u, _) => p u
  | _ => false

theorem mask_sound (p : Code → Bool) (q : Oracle Config) :
    SoundCache headStep q (mask p) := by
  apply soundCache_of_refutes
  intro x hx
  unfold mask at hx
  split at hx
  · exact ⟨4, .forced rfl (.forced rfl (.forced rfl (.reject rfl)))⟩
  · contradiction

private theorem mask_query (p : Code → Bool) (us : List Code) :
    mask p (query us, []) = false := by cases us <;> rfl

/-- With left-first decisions each trial finds the first unseen key.
Fuel includes the four inspections for a rejection certificate. -/
theorem trial (p : Code → Bool) (us : List Code) (anchor : Config) (spare : ℕ) :
    trialResult (memoStep headStep (mask p)) (fun _ => false)
      (3 * us.length + (spare + 4)) (query us, []) anchor =
    match us.find? (fun u => !p u) with
    | none => .accepted
    | some u => .rejected (dead u, []) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.length_cons, show 3 * (us.length + 1) + (spare + 4) =
      3 * us.length + (spare + 4) + 3 by omega]
    generalize hn : 3 * us.length + (spare + 4) = n at *
    change trialResult _ _ (n + 1) (Code.j, [dead u, query us]) _ = _
    simp only [trialResult, memoStep, headStep, mask_query]
    rw [show mask p (dead u, []) = p u from rfl]
    cases hp : p u
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      simp only [List.find?_cons, hp, Bool.not_false]
      rfl
    · simpa [List.find?_cons, hp] using ih

theorem retry (q : Oracle Config) (us : List Code) :
    success (memoStep headStep (mask fun _ => true)) q (3 * us.length + 1) (query us, []) = 1 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.length_cons, show 3 * (us.length + 1) + 1 = 3 * us.length + 1 + 3 by omega]
    change success _ _ (3 * us.length + 1 + 1) (Code.j, [dead u, query us]) = _
    simp only [success, memoStep, headStep, mask_query]
    exact ih

/-- A left-first trial cannot win with fewer syntactic entries than
distinct payloads, regardless of which entries were retained. -/
theorem raw_lower (us : List Code) (seen : Finset Code) (h : seen.card < us.toFinset.card) :
    ∃ u ∈ us, u ∉ seen ∧
      trialResult (memoStep headStep (mask fun v => decide (v ∈ seen))) (fun _ => false)
        (3 * us.length + (0 + 4)) (query us, []) (query us, []) = .rejected (dead u, []) := by
  rw [trial]
  cases hf : us.find? (fun v => !decide (v ∈ seen)) with
  | none =>
    have hsub : ∀ v ∈ us, v ∈ seen := by simpa using hf
    exact False.elim (h.not_ge (Finset.card_le_card fun v hv => hsub v (List.mem_toFinset.mp hv)))
  | some u =>
    exact ⟨u, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩

private theorem ofTerm_inj : Function.Injective Code.ofTerm := by
  intro a b h
  induction a generalizing b <;> cases b <;> simp only [Code.ofTerm, reduceCtorEq, Code.app.injEq, Term.app.injEq] at h ⊢
  rename_i ih₁ ih₂ _ _
  exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Each asymmetric join contributes a bit of syntactic multiplicity. -/
noncomputable def payloads (t : Term) : List Code :=
  (Finset.univ.image (Code.ofTerm ∘ t.applyJSwaps)).toList

theorem payloads_card (t : Term) : (payloads t).toFinset.card = 2 ^ t.asymJCount := by
  rw [payloads, Finset.toList_toFinset, Finset.card_image_of_injective _
    (ofTerm_inj.comp (Term.applyJSwaps_injective t)), Finset.card_univ, Term.card_JSwaps]

theorem unbounded_bits (n : ℕ) : ∃ t : Term, n ≤ t.asymJCount := by
  induction n with
  | zero => exact ⟨.s, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨.app (.app .s (.app (.app .j .bottom) .top)) t, ?_⟩
    have h := (Term.asymJFlag_eq_true_iff .bottom .top).mpr
      (by simpa only [Behavior.denote_bottom, Behavior.denote_top] using Behavior.bot_ne_top)
    rw [Term.asymJCount, Term.asymJCount, h]
    simp only [↓reduceIte]
    omega

theorem separation (t : Term) (q : Oracle Config) :
    let us := payloads t
    (∀ seen : Finset Code, seen.card < 2 ^ t.asymJCount →
      ∃ u ∈ us, u ∉ seen ∧ Refutes headStep (dead u, []) 4 ∧
        trialResult (memoStep headStep (mask fun v => decide (v ∈ seen))) (fun _ => false)
          (3 * us.length + 4) (query us, []) (query us, []) = .rejected (dead u, [])) ∧
    (∀ u v, Behavior.ofCode (dead u) = Behavior.ofCode (dead v)) ∧
    success (memoStep headStep (mask fun _ => true)) q (3 * us.length + 1) (query us, []) = 1 := by
  intro us
  refine ⟨?_, fun u v => (dead_bottom u).trans (dead_bottom v).symm, retry q us⟩
  intro seen h
  rw [← payloads_card] at h
  obtain ⟨u, hu, hn, he⟩ := raw_lower us seen h
  exact ⟨u, hu, hn, dead_refutes u, he⟩

/-- Each uncached alternative contributes one independent fair decision. -/
theorem fair_trial (us : List Code) (seen : Finset Code) :
    success (memoStep headStep (mask fun u => decide (u ∈ seen))) fairOracle
      (3 * us.length + 1) (query us, []) =
    (1 / 2 : ℝ) ^ (us.filter fun u => decide (u ∉ seen)).length := by
  induction us with
  | nil => simp [query, success, memoStep, headStep]
  | cons u us ih =>
    let p := fun v => decide (v ∈ seen)
    rw [List.length_cons, show 3 * (us.length + 1) + 1 = 3 * us.length + 1 + 3 by omega]
    change success (memoStep headStep (mask p)) fairOracle (3 * us.length + 1 + 1)
      (Code.j, [dead u, query us]) = _
    have hz : success (memoStep headStep (mask p)) fairOracle (3 * us.length + 1)
        (dead u, []) = 0 := by
      have hr : Refutes (memoStep headStep (mask p)) (dead u, []) 4 :=
        .forced rfl (.forced rfl (.forced rfl (.reject rfl)))
      exact hr.success_eq_zero _ _
    rw [success]
    simp only [memoStep, headStep, mask_query, show mask p (dead u, []) = p u from rfl]
    by_cases h : u ∈ seen
    · simpa [p, h] using ih
    · have hp : p u = false := by simp [p, h]
      simp only [hp, hz, mul_zero, zero_add]
      rw [show success (memoStep headStep (mask p)) fairOracle (3 * us.length + 1)
        (query us, []) = _ from ih]
      simp [h, pow_succ', fairOracle]
      ring

/-- Even if every failed trial adds a distinct key, at least half the
probability survives the first N - 1 trials for N distinct alternatives.
The table on trial j can be any table of size at most j. -/
theorem fair_survival (t : Term) (cache : ℕ → Finset Code) (hc : ∀ j, (cache j).card ≤ j)
    (n : ℕ) (hn : n < 2 ^ t.asymJCount) :
    let us := payloads t
    1 / 2 ≤ ∏ j ∈ Finset.range n, (1 - success
      (memoStep headStep (mask fun u => decide (u ∈ cache j))) fairOracle
      (3 * us.length + 1) (query us, [])) := by
  intro us
  let N := 2 ^ t.asymJCount
  let d := fun j => (us.filter fun u => decide (u ∉ cache j)).length
  have hd (j) : N ≤ d j + j := by
    have hsub : us.toFinset ⊆ (us.filter fun u => decide (u ∉ cache j)).toFinset ∪ cache j := by
      intro u hu
      by_cases h : u ∈ cache j
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (by simpa [h] using hu)
    exact (payloads_card t).symm.le.trans ((Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _) (hc j))))
  simp_rw [fair_trial]
  have hprod (k : ℕ) (hk : k ≤ N) :
      1 - (1 / 2 : ℝ) ^ (N - k) ≤ ∏ j ∈ Finset.range k, (1 - (1 / 2 : ℝ) ^ d j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hl : (1 / 2 : ℝ) ^ d k ≤ (1 / 2 : ℝ) ^ (N - k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hd k; omega)
      have hp : 0 ≤ 1 - (1 / 2 : ℝ) ^ (N - k) :=
        sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      apply le_trans _ (mul_le_mul (ih (by omega)) (sub_le_sub_left hl 1)
        hp (hp.trans (ih (by omega))))
      rw [show N - k = N - (k + 1) + 1 by omega, pow_succ]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ (N - (k + 1)))]
  have hn' : n < N := hn
  apply le_trans _ (hprod n hn'.le)
  have h : (1 / 2 : ℝ) ^ (N - n) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- The tail sum defining expected attempts is at least half the number
of distinct payloads for every such syntactic cache schedule. -/
theorem fair_attempts (t : Term) (cache : ℕ → Finset Code) (hc : ∀ j, (cache j).card ≤ j) :
    let us := payloads t
    ENNReal.ofReal ((2 : ℝ) ^ t.asymJCount / 2) ≤ adaptiveAttempts (fun j =>
      success (memoStep headStep (mask fun u => decide (u ∈ cache j))) fairOracle
        (3 * us.length + 1) (query us, [])) := by
  intro us
  unfold adaptiveAttempts
  apply le_trans _ (ENNReal.sum_le_tsum (Finset.range (2 ^ t.asymJCount)))
  have he : (2 : ℝ) ^ t.asymJCount / 2 =
      ∑ _ ∈ Finset.range (2 ^ t.asymJCount), (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
  rw [he, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num)]
  exact Finset.sum_le_sum fun j hj =>
    ENNReal.ofReal_le_ofReal (fair_survival t cache hc j (Finset.mem_range.mp hj))

end Spine
end Hstar.Angelic
