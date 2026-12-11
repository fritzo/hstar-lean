module

public import Hstar.Constants
public import Hstar.ForMathlib.MarkovTwistPath
import Hstar.Pair.JoinObstruction

/-!
# Decision-only guidance on a finite lambda-join search graph

A chain of K reductions contributes no branch decisions. A separate
three-alternative join illustrates how exact bottom pruning and biased
choice can complement each other for a specified target behavior.
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.Diffusion.DecisionGuidance

open Observation.Behavior

/-- Insert a sequence of designated, deterministic K contractions. -/
def padded : ℕ → Term → Term
  | 0, t => t
  | n + 1, t => .app (.app .k (padded n t)) .identity

theorem padded_step (n : ℕ) (t : Term) : Step (padded (n + 1) t) (padded n t) :=
  .k _ _

theorem padded_reduces (n : ℕ) (t : Term) : Reduces (padded n t) t := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .head (padded_step n t) ih

theorem padded_denote (n : ℕ) (t : Term) :
    (Algebra.denote (padded n t) : Observation.Behavior) = Algebra.denote t :=
  Algebra.reduces_sound (padded_reduces n t)

/-- The target is the identity term. The other branches expose K and bottom. -/
def branch (n : ℕ) (i : Fin 3) : Term :=
  padded n (if i = 0 then .identity else if i = 1 then .k else .bottom)

/-- The unrestricted search expression. The branch index is separate from
the syntax of its deterministic propagation chain. -/
def joinRoot (n : ℕ) : Term :=
  .app (.app .j (.app (.app .j (branch n 0)) (branch n 1))) (branch n 2)

private theorem k_ne_bot : (Algebra.denote .k : Observation.Behavior) ≠ ⊥ := by
  intro eq
  have he := k_apply (Algebra.denote .identity) ⊥
  rw [eq, bot_apply, bot_apply] at he
  exact identity_ne_bot he.symm

private theorem k_ne_identity :
    (Algebra.denote .k : Observation.Behavior) ≠ Algebra.denote .identity := by
  intro eq
  have he := k_apply (Algebra.denote .identity) ⊥
  rw [eq, Observation.Behavior.identity_apply, Observation.Behavior.identity_apply] at he
  exact identity_ne_bot he.symm

/-- Pruning the bottom branch leaves the same contextual behavior. -/
theorem joinRoot_denote (n : ℕ) :
    (Algebra.denote (joinRoot n) : Observation.Behavior) =
      (Algebra.denote .identity : Observation.Behavior) ⊔ Algebra.denote .k := by
  change app (app (Algebra.denote .j)
    (app (app (Algebra.denote .j) (Algebra.denote (branch n 0))) (Algebra.denote (branch n 1))))
    (Algebra.denote (branch n 2)) = _
  rw [j_apply, j_apply]
  norm_num [branch, padded_denote]

/-- Bottom is the only branch deleted by the deductive mask. -/
theorem branch_denote_eq_bot_iff (n : ℕ) (i : Fin 3) :
    (Algebra.denote (branch n i) : Observation.Behavior) = ⊥ ↔ i = 2 := by
  fin_cases i <;> norm_num [branch, padded_denote, identity_ne_bot, k_ne_bot, denote_bottom]

/-- Only the first branch reaches the designated target behavior. -/
theorem branch_denote_eq_target_iff (n : ℕ) (i : Fin 3) :
    (Algebra.denote (branch n i) : Observation.Behavior) = Algebra.denote .identity ↔ i = 0 := by
  fin_cases i <;> norm_num [branch, padded_denote, k_ne_identity, denote_bottom, Ne.symm identity_ne_bot]

/-- The unnormalized proposal weight of the target is `a`. Each decoy
has unit weight. -/
noncomputable def proposal (a : ℝ) (i : Fin 3) : ℝ := if i = 0 then a else 1

/-- The score improves the ranking of the target versus K, but regards the
bottom branch as promising unless the deductive mask deletes it. -/
noncomputable def scores (a : ℝ) (i : Fin 3) : ℝ := if i = 1 then a else 1

/-- Probability of reaching the target in one decision and its forced
propagation block, under a normalized weighted choice of retained branch. -/
noncomputable def success (n : ℕ) (kept : Finset (Fin 3)) (a : ℝ) (value : Fin 3 → ℝ) : ℝ := by
  classical
  exact (∑ i ∈ kept.filter (fun i =>
    (Algebra.denote (branch n i) : Observation.Behavior) = Algebra.denote .identity),
      proposal a i * value i) / (∑ i ∈ kept, proposal a i * value i)

theorem success_eq (n : ℕ) (kept : Finset (Fin 3)) (a : ℝ) (value : Fin 3 → ℝ)
    (h : (0 : Fin 3) ∈ kept) :
    success n kept a value = a * value 0 / (∑ i ∈ kept, proposal a i * value i) := by
  classical
  unfold success
  simp only [branch_denote_eq_target_iff]
  simp [Finset.sum_filter, h, proposal]

/-- Pruning alone and approximate guidance alone both have success at most
`a`. Together they succeed with probability one half, at any padding depth. -/
theorem pruning_guidance_synergy (n : ℕ) {a : ℝ} (ha : 0 < a) :
    let live := Finset.univ.erase (2 : Fin 3)
    success n live a (fun _ => 1) ≤ a ∧
      success n Finset.univ a (scores a) ≤ a ∧
      success n live a (scores a) = 1 / 2 := by
  have hzero : (0 : Fin 3) ∈ Finset.univ.erase (2 : Fin 3) := by decide
  have hset : Finset.univ.erase (2 : Fin 3) = ({0, 1} : Finset (Fin 3)) := by decide
  dsimp only
  rw [success_eq n _ a _ hzero, success_eq n _ a _ (Finset.mem_univ 0),
    success_eq n _ a _ hzero, hset]
  simp only [Fin.sum_univ_three, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.sum_singleton]
  norm_num [proposal, scores]
  refine ⟨?_, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < a + 1)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0 < a + a + 1)).mpr
    nlinarith
  · field_simp [ha.ne']
    ring

/-- Running one independent attempt at each decision multiplies the
corresponding success factors, so the separate strategies can lose
exponentially in the number of required successful branch choices. -/
theorem pruning_guidance_repeated (n d : ℕ) {a : ℝ} (ha : 0 < a) :
    let live := Finset.univ.erase (2 : Fin 3)
    success n live a (fun _ => 1) ^ d ≤ a ^ d ∧
      success n Finset.univ a (scores a) ^ d ≤ a ^ d ∧
      success n live a (scores a) ^ d = (1 / 2) ^ d := by
  obtain ⟨prune, guide, both⟩ := pruning_guidance_synergy n ha
  have hn (s : Finset (Fin 3)) (value : Fin 3 → ℝ) (pos : ∀ i, 0 ≤ value i) :
      0 ≤ success n s a value := by
    classical
    apply div_nonneg <;> exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (by unfold proposal; split <;> positivity) (pos i)
  exact ⟨pow_le_pow_left₀ (hn _ _ (fun _ => by norm_num)) prune _,
    pow_le_pow_left₀ (hn _ _ (fun i => by unfold scores; split <;> positivity)) guide _,
    congrArg (fun p : ℝ => p ^ d) both⟩

/-- A raw scheduling choice between contraction and holding.
Their exact scores are equal, and the learned scores have opposite
log-value errors of magnitude `ε`. -/
noncomputable def progressProbability (ε : ℝ) : ℝ :=
  Real.exp (-ε) / (Real.exp (-ε) + Real.exp ε)

/-- At positive remaining depth the policy either contracts once or spends
a step holding. Depth zero is already finished. -/
noncomputable def paddingKernel (ε : ℝ) (i j : ℕ) : ℝ :=
  if i = 0 then if j = 0 then 1 else 0
  else if j + 1 = i then progressProbability ε else if j = i then 1 - progressProbability ε else 0

theorem paddingKernel_options (ε : ℝ) (n : ℕ) (t : Term) :
    0 ≤ paddingKernel ε (n + 1) n ∧ 0 ≤ paddingKernel ε (n + 1) (n + 1) ∧
      paddingKernel ε (n + 1) n + paddingKernel ε (n + 1) (n + 1) = 1 ∧
      (Algebra.denote (padded (n + 1) t) : Observation.Behavior) = Algebra.denote (padded n t) := by
  have leOne : progressProbability ε ≤ 1 :=
    (div_le_one (by positivity : 0 < Real.exp (-ε) + Real.exp ε)).mpr
      (le_add_of_nonneg_right (Real.exp_pos ε).le)
  have hn : 0 ≤ progressProbability ε := by unfold progressProbability; positivity
  simp [paddingKernel, hn, sub_nonneg.mpr leOne, padded_denote]

private theorem padding_pathWeight (ε : ℝ) (n : ℕ) :
    pathWeight (fun _ => paddingKernel ε) (fun i => n - i) n = progressProbability ε ^ n := by
  rw [pathWeight, ← Finset.card_range n, ← Finset.prod_const, Finset.card_range]
  exact Finset.prod_congr rfl fun i hi => by
    have hin := Finset.mem_range.mp hi
    rw [paddingKernel, ite_eq_right (by omega : n - i ≠ 0),
      ite_eq_left (by omega : n - (i + 1) + 1 = n - i)]

/-- A deadline of `n` steps for `n` contractions requires the unique
all-progress path. Querying the biased scores makes this path at least
exponentially less likely in its length, even though both raw options
remain in the same contextual class. Certified propagation removes the
scheduling choices. -/
theorem padding_deadline_loss (ε : ℝ) (n : ℕ) :
    pathWeight (fun _ => paddingKernel ε) (fun i => n - i) n ≤
      Real.exp (-(n : ℝ) * ε) * pathWeight (fun _ => paddingKernel 0) (fun i => n - i) n := by
  have hsum : 2 ≤ Real.exp (-ε) + Real.exp ε := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos ε)
    rw [add_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp ε - 1)]
  have hprob : progressProbability ε ≤ Real.exp (-ε) * (1 / 2) := by
    unfold progressProbability
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hsum
  rw [padding_pathWeight, padding_pathWeight, neg_mul, ← mul_neg, Real.exp_nat_mul]
  have hp0 : progressProbability 0 = 1 / 2 := by norm_num [progressProbability]
  rw [hp0, ← mul_pow]
  exact pow_le_pow_left₀ (by unfold progressProbability; positivity) hprob n

end Hstar.Diffusion.DecisionGuidance
