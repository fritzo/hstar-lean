module

public import Hstar.Bohm.Rename
import Hstar.AdjointPairs
public import Hstar.Diffusion.BehavioralMetric

/-!
# Limits from bounded probes and bounded patches

A strictly nested family of finite Church-pair Böhm trees has one possible
threshold per probe and one per candidate patch. Pigeonholing these
thresholds gives hard adjacent pairs for any prescribed finite budgets.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

local notation "TOP" => (Top.top : Behavior)

/-- A right-nested Church-pair tree, with TOP in every first field and BOT
at the end of the chain of second fields. -/
def nestedPairTree : ℕ → Bohm 0
  | 0 => .bot
  | n + 1 => .lam (.head 0 (.cons .top (.cons ((nestedPairTree n).rename Fin.elim0) .nil)))

/-- The behavior of the finite tree with the indicated number of pairs. -/
def nestedPair (n : ℕ) : Behavior := (nestedPairTree n).denote Fin.elim0

@[simp] theorem nestedPair_zero : nestedPair 0 = ⊥ := Bohm.denote_bot _

theorem nestedPair_succ (n : ℕ) : nestedPair (n + 1) = Algebra.pair TOP (nestedPair n) := by
  apply ext
  intro f
  unfold nestedPair
  rw [nestedPairTree, Bohm.denote_lam_apply, Bohm.denote_head_values, BohmArgs.values,
    BohmArgs.values, BohmArgs.values, Bohm.denote_top, Bohm.denote_rename, pair_apply]
  have env : (fun i => Fin.cases f Fin.elim0 (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → Behavior) :=
    funext fun i => Fin.elim0 i
  rw [env, Fin.cases_zero]
  rfl

theorem nestedPair_strictMono : StrictMono nestedPair := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero =>
    rw [nestedPair_zero, nestedPair_succ, nestedPair_zero]
    apply bot_lt_iff_ne_bot.mpr
    intro h
    have h' := congrArg (fun p => app p (Algebra.denote .k)) h
    rw [pair_apply, k_apply, bot_apply] at h'
    exact _root_.top_ne_bot h'
  | succ n ih =>
    calc
      nestedPair (n + 1) = Algebra.pair TOP (nestedPair n) := nestedPair_succ n
      _ < Algebra.pair TOP (nestedPair (n + 1)) := by
        apply lt_of_le_not_ge (pair_mono le_rfl ih.le)
        intro h
        have h' := app_mono h (le_refl (app (Algebra.denote .k) (Algebra.denote .identity)))
        simp only [pair_apply, k_apply, identity_apply] at h'
        exact ih.not_ge h'
      _ = nestedPair (n + 1 + 1) := (nestedPair_succ (n + 1)).symm

private theorem exists_unmarked_edge {ι : Type*} (s : Finset ι) (marks : ι → ℕ → Prop)
    (once : ∀ i {m n}, marks i m → marks i n → m = n) :
    ∃ n ≤ s.card, ∀ i ∈ s, ¬ marks i n := by
  classical
  by_contra! h
  choose label member mark using h
  let f : ℕ → ι := fun n => if hn : n ≤ s.card then label n hn else label 0 (Nat.zero_le _)
  have spec (n : ℕ) (hn : n ∈ Finset.range (s.card + 1)) : f n ∈ s ∧ marks (f n) n := by
    have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    simpa [f, hn'] using And.intro (member n hn') (mark n hn')
  have count := Finset.card_le_card_of_injOn
    (s := Finset.range (s.card + 1)) (t := s) f
    (fun n hn => (spec n hn).1)
    (fun m hm n hn eq => once (f m) (spec m hm).2 (eq ▸ (spec n hn).2))
  simp at count

/-- Within the first probes.card + patches.card + 1 edges of the nested
pair family, some edge is invisible to every listed probe and admits no
strictly improving, below-target patch from the listed raw terms. -/
theorem exists_nestedPair_edge_blind_to_budgets (probes patches : Finset Term) :
    ∃ n ≤ probes.card + patches.card,
      (∀ c ∈ probes, lhsAccepts c (nestedPair n) ↔ lhsAccepts c (nestedPair (n + 1))) ∧
      (∀ t ∈ patches, (Algebra.denote t : Behavior) ≤ nestedPair (n + 1) →
        (Algebra.denote t : Behavior) ≤ nestedPair n) := by
  let marks (n : ℕ) : Sum Term Term → Prop
    | .inl c => ¬ lhsAccepts c (nestedPair n) ∧ lhsAccepts c (nestedPair (n + 1))
    | .inr t => ¬ (Algebra.denote t : Behavior) ≤ nestedPair n ∧
        (Algebra.denote t : Behavior) ≤ nestedPair (n + 1)
  have threshold {P : ℕ → Prop} (mono : Monotone P) {m n : ℕ}
      (hm : ¬ P m ∧ P (m + 1)) (hn : ¬ P n ∧ P (n + 1)) : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact False.elim (hn.1 (mono h hm.2))
    · exact h
    · exact False.elim (hm.1 (mono h hn.2))
  obtain ⟨n, hn, quiet⟩ := exists_unmarked_edge (probes.disjSum patches) (fun i n => marks n i) (by
    intro i m n hm hn
    cases i with
    | inl c => exact threshold ((lhsAccepts_mono c).comp nestedPair_strictMono.monotone) hm hn
    | inr t =>
      exact threshold (P := fun k => (Algebra.denote t : Behavior) ≤ nestedPair k)
        (fun _ _ h ha => ha.trans (nestedPair_strictMono.monotone h)) hm hn)
  refine ⟨n, by simpa using hn, ?_, ?_⟩
  · intro c hc
    refine ⟨lhsAccepts_mono c (nestedPair_strictMono.monotone (Nat.le_succ _)), fun h => ?_⟩
    by_contra hn
    exact quiet (.inl c) (Finset.inl_mem_disjSum.mpr hc) ⟨hn, h⟩
  · intro t ht below
    by_contra hn
    exact quiet (.inr t) (Finset.inr_mem_disjSum.mpr ht) ⟨hn, below⟩

end Hstar.Observation.Behavior

namespace Hstar.Diffusion.GrammarWeights

open Observation.Behavior

variable {G : GrammarWeights}

/-- A statistical query on a probe drawn from the grammar and labeled with
its convergence bit on the current behavior. -/
noncomputable def probeQuery (G : GrammarWeights) (query : Term → Bool → ℝ)
    (x : Observation.Behavior) : ℝ :=
  open scoped Classical in
  ∑' c, G.infiniteMass c * (if lhsAccepts c x then query c true else query c false)

/-- The expectation of any zero-to-one query of a grammar probe and its
label changes by at most the behavioral distance. -/
theorem abs_probeQuery_sub_le_behavioralDist (critical : 4 * G.app * G.leafWeight ≤ 1)
    (query : Term → Bool → ℝ) (bounded : ∀ c b, query c b ∈ Set.Icc (0 : ℝ) 1)
    (x y : Observation.Behavior) :
    |G.probeQuery query x - G.probeQuery query y| ≤ G.behavioralDist x y := by
  classical
  let obs (z : Observation.Behavior) (c : Term) :=
    if lhsAccepts c z then query c true else query c false
  let value (z : Observation.Behavior) (c : Term) := G.infiniteMass c * obs z c
  have obsBound (z : Observation.Behavior) (c : Term) : obs z c ∈ Set.Icc (0 : ℝ) 1 := by
    unfold obs
    split
    · exact bounded c true
    · exact bounded c false
  have summed (z : Observation.Behavior) : Summable (value z) :=
    Summable.of_nonneg_of_le (fun c => mul_nonneg (G.infiniteMass_pos critical c).le (obsBound z c).1)
      (fun c => mul_le_of_le_one_right (G.infiniteMass_pos critical c).le (obsBound z c).2)
      (G.summable_infiniteMass critical)
  have queryEq (z : Observation.Behavior) : G.probeQuery query z = ∑' c, value z c := by
    unfold probeQuery
    apply tsum_congr
    intro c
    by_cases h : lhsAccepts c z <;> simp [value, obs, h]
  let differs (c : Term) := ¬ (lhsAccepts c x ↔ lhsAccepts c y)
  have sumBound (z w : Observation.Behavior)
      (agrees : ∀ c, ¬ differs c → obs z c = obs w c) :
      G.probeQuery query z - G.probeQuery query w ≤ G.probeMass differs := by
    rw [queryEq, queryEq, ← Summable.tsum_sub (summed z) (summed w)]
    unfold probeMass
    apply ((summed z).sub (summed w)).tsum_le_tsum _ (G.summable_probeMass critical differs)
    intro c
    by_cases h : differs c
    · rw [ite_eq_left h]
      unfold value
      have m := (G.infiniteMass_pos critical c).le
      exact (sub_le_self _ (mul_nonneg m (obsBound w c).1)).trans
        (mul_le_of_le_one_right m (obsBound z c).2)
    · simp [h, value, agrees c h]
  have agreement (c : Term) (h : ¬ differs c) : obs x c = obs y c := by
    have same : lhsAccepts c x ↔ lhsAccepts c y := Classical.not_not.mp h
    by_cases hx : lhsAccepts c x
    · simp [obs, hx, same.mp hx]
    · have hy : ¬ lhsAccepts c y := fun hy => hx (same.mpr hy)
      simp [obs, hx, hy]
  rw [G.behavioralDist_eq_probeMass critical]
  apply abs_le.mpr
  exact ⟨by linarith [sumBound y x (fun c h => (agreement c h).symm)], sumBound x y agreement⟩

/-- Inflating the application production weights multiplies each program
weight by an exponential in its application count. -/
private theorem weight_app_scale (r : ℝ) (hr : 0 < r) (t : Term) :
    ({ G with app := G.app * r, app_pos := mul_pos G.app_pos hr } : GrammarWeights).weight t =
      G.weight t * r ^ t.appCount := by
  induction t with
  | s | k | j => simp [weight, Term.appCount]
  | app f x ihf ihx =>
    simp only [weight, Term.appCount, ihf, ihx, pow_add, pow_one]
    ring

/-- Beyond an application budget, the probe mass is exponentially small
when the application production can be increased by a factor greater than
one while retaining a finite partition function. -/
theorem probeMass_appCount_tail_le (r : ℝ) (hr : 1 ≤ r)
    (valid : 4 * (G.app * r) * G.leafWeight ≤ 1) (k : ℕ) :
    G.probeMass (fun c => k ≤ c.appCount) ≤
      ({ G with app := G.app * r, app_pos := mul_pos G.app_pos (zero_lt_one.trans_le hr) } :
        GrammarWeights).totalWeight / (G.totalWeight * r ^ k) := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let G' : GrammarWeights := { G with app := G.app * r, app_pos := mul_pos G.app_pos hr0 }
  have hG' : 4 * G'.app * G'.leafWeight ≤ 1 := valid
  have hG : 4 * G.app * G.leafWeight ≤ 1 := by
    calc
      _ ≤ 4 * (G.app * r) * G.leafWeight := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right G.app_pos.le hr) (by norm_num))
          G.leafWeight_pos.le
      _ ≤ 1 := valid
  have den : 0 < G.totalWeight * r ^ k := mul_pos (G.totalWeight_pos hG) (pow_pos hr0 _)
  change _ ≤ G'.totalWeight / (G.totalWeight * r ^ k)
  rw [totalWeight, ← tsum_div_const]
  apply (G.summable_probeMass hG _).tsum_le_tsum _ ((G'.summable_weight hG').div_const _)
  intro c
  have scale : G'.weight c = G.weight c * r ^ c.appCount := weight_app_scale r hr0 c
  by_cases hc : k ≤ c.appCount
  · rw [ite_eq_left hc, scale, le_div_iff₀ den, infiniteMass, ← mul_assoc,
      div_mul_cancel₀ _ (G.totalWeight_pos hG).ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hc) (G.weight_pos c).le
  · rw [ite_eq_right hc]
    exact div_nonneg (G'.weight_pos c).le den.le

/-- The countable grammar has a size tail with factor 4 times the
application weight times the sum of leaf weights. -/
theorem probeMass_appCount_tail_le_geometric (critical : 4 * G.app * G.leafWeight ≤ 1) (k : ℕ) :
    G.probeMass (fun c => k ≤ c.appCount) ≤
      (2 * G.leafWeight / G.totalWeight) * (4 * G.app * G.leafWeight) ^ k := by
  let rate := 4 * G.app * G.leafWeight
  have ratePos : 0 < rate := mul_pos (mul_pos (by norm_num) G.app_pos) G.leafWeight_pos
  have inflated : 4 * (G.app * rate⁻¹) * G.leafWeight = 1 := by
    calc
      _ = rate * rate⁻¹ := by unfold rate; ring
      _ = 1 := mul_inv_cancel₀ ratePos.ne'
  have h := G.probeMass_appCount_tail_le rate⁻¹ (one_le_inv₀ ratePos |>.mpr critical) inflated.le k
  let G' : GrammarWeights := { G with app := G.app * rate⁻¹, app_pos := mul_pos G.app_pos (inv_pos.mpr ratePos) }
  have hG' : 4 * G'.app * G'.leafWeight ≤ 1 := inflated.le
  have total : G'.totalWeight ≤ 2 * G.leafWeight :=
    le_of_tendsto' (G'.tendsto_depthPartition hG') (G'.depthPartition_le hG')
  refine h.trans ((div_le_div_of_nonneg_right total ?_).trans_eq ?_)
  · exact (mul_pos (G.totalWeight_pos critical) (pow_pos (inv_pos.mpr ratePos) k)).le
  · change 2 * G.leafWeight / (G.totalWeight * rate⁻¹ ^ k) = _ * rate ^ k
    rw [inv_pow, ← div_eq_mul_inv, div_div_eq_mul_div, div_mul_eq_mul_div]

/-- Any raw term with at most k applications has binary-tree height at
most k. -/
theorem _root_.Hstar.Term.depth_le_appCount (t : Term) : t.depth ≤ t.appCount := by
  induction t with
  | s | k | j => rfl
  | app f x ihf ihx =>
    simp only [Term.depth, Term.appCount, Nat.succ_le_succ_iff, max_le_iff]
    omega

/-- A pair of consecutive finite trees can force all distinguishing probes
and all strictly improving sound patches to exceed an application budget.
The improvement of any sound patch is bounded by the total distance. -/
theorem exists_nestedPair_hard_edge (critical : 4 * G.app * G.leafWeight ≤ 1) (k : ℕ) :
    ∃ n ≤ 2 * (Term.depthTerms k).card,
      0 < G.behavioralDist (nestedPair n) (nestedPair (n + 1)) ∧
      G.behavioralDist (nestedPair n) (nestedPair (n + 1)) ≤ G.probeMass (fun c => k + 1 ≤ c.appCount) ∧
      (∀ t : Term, t.appCount ≤ k → (Algebra.denote t : Observation.Behavior) ≤ nestedPair (n + 1) →
        nestedPair n ⊔ (Algebra.denote t : Observation.Behavior) = nestedPair n) := by
  obtain ⟨n, hn, probes, patches⟩ :=
    exists_nestedPair_edge_blind_to_budgets (Term.depthTerms k) (Term.depthTerms k)
  have strict := nestedPair_strictMono (Nat.lt_succ_self n)
  let := G.behavioralMetric critical
  have positive : 0 < G.behavioralDist (nestedPair n) (nestedPair (n + 1)) :=
    dist_pos.mpr strict.ne
  refine ⟨n, by omega, positive, ?_, ?_⟩
  · rw [G.behavioralDist_eq_probeMass critical]
    apply G.probeMass_mono critical
    intro c differs
    by_contra! small
    exact differs (probes c (Term.mem_depthTerms.mpr (c.depth_le_appCount.trans (by omega))))
  · intro t small below
    exact sup_eq_left.mpr (patches t (Term.mem_depthTerms.mpr (t.depth_le_appCount.trans small)) below)

end Hstar.Diffusion.GrammarWeights
