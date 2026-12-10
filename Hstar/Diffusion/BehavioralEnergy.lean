module

public import Hstar.Diffusion.BehavioralMetric
import Hstar.Diffusion.PCFGQuotient
import Hstar.Diffusion.ProbeEnergy

/-!
# Behavioral displacement and leaf edits

The mean distance traveled in a stationary step is twice the sum of the
Dirichlet energies of the square-root-weighted closed probes. A selector can
move between the two extremes of behavior even when the edited leaf is deep
in the syntax.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

open Diffusion

/-- The convergence bit scaled by the square root of its grammar mass. -/
noncomputable def lhsWeightedProbe (G : GrammarWeights) (c : Term) (x : Behavior) : ℝ :=
  open scoped Classical in
  if lhsAccepts c x then Real.sqrt (G.infiniteMass c) else 0

theorem lhsWeightedProbe_sub_sq {G : GrammarWeights} (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Term) (x y : Behavior) :
    (lhsWeightedProbe G c x - lhsWeightedProbe G c y) ^ 2 =
      open scoped Classical in
      if ¬ (lhsAccepts c x ↔ lhsAccepts c y) then G.infiniteMass c else 0 := by
  classical
  by_cases hx : lhsAccepts c x <;> by_cases hy : lhsAccepts c y <;>
    simp [lhsWeightedProbe, hx, hy, Real.sq_sqrt (G.infiniteMass_pos critical c).le]

end Hstar.Observation.Behavior

namespace Hstar.ReversibleChain

open Observation.Behavior Diffusion

variable {α β : Type*} [Fintype α] [Fintype β] (C : ReversibleChain α)

omit [Fintype β] in
/-- Stationary mean of the behavioral distance between consecutive states. -/
noncomputable def behavioralJumpMean (read : α → Observation.Behavior) (G : GrammarWeights) : ℝ :=
  C.mean (fun x => ∑ y, C.kernel x y * G.behavioralDist (read x) (read y))

omit [Fintype β] in
/-- The exact mean displacement, as a sum of energies of weighted
left-hand-side probes. Each summand is half the weighted stationary flow
through the corresponding convergence cut. -/
theorem behavioralJumpMean_eq_tsum_dirichlet (read : α → Observation.Behavior)
    {G : GrammarWeights} (critical : 4 * G.app * G.leafWeight ≤ 1) :
    C.behavioralJumpMean read G =
      ∑' c, 2 * C.dirichlet (lhsWeightedProbe G c ∘ read) (lhsWeightedProbe G c ∘ read) := by
  classical
  let differs (x y : α) (c : Term) := ¬ (lhsAccepts c (read x) ↔ lhsAccepts c (read y))
  let term (x y : α) (c : Term) :=
    C.flow x y * (if differs x y c then G.infiniteMass c else 0)
  have addable (x y : α) : Summable (term x y) := by
    apply ((G.summable_probeMass critical (differs x y)).mul_left (C.flow x y)).congr
    intro c
    by_cases h : differs x y c <;> simp [term, h]
  have row (x y : α) : C.flow x y * G.behavioralDist (read x) (read y) = ∑' c, term x y c := by
    rw [G.behavioralDist_eq_probeMass critical, GrammarWeights.probeMass, ← tsum_mul_left]
    apply tsum_congr
    intro c
    by_cases h : differs x y c <;> simp [term, h, differs] at *
  have exchange (x : α) : (∑ y, ∑' c, term x y c) = ∑' c, ∑ y, term x y c :=
    (Summable.tsum_finsetSum (fun y _ => addable x y)).symm
  have rowSummable (x : α) (s : Finset α) : Summable (fun c => ∑ y ∈ s, term x y c) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert y s fresh ih =>
      simp only [Finset.sum_insert fresh]
      exact (addable x y).add ih
  have total : (∑ x, ∑' c, ∑ y, term x y c) = ∑' c, ∑ x, ∑ y, term x y c :=
    (Summable.tsum_finsetSum (fun x _ => rowSummable x Finset.univ)).symm
  simp only [behavioralJumpMean, mean, Finset.mul_sum, ← mul_assoc, C.mass_mul_kernel, row, exchange]
  rw [total]
  congr 1
  funext c
  rw [C.two_mul_dirichlet_eq_sum_flow_sq]
  simp only [Function.comp_apply, lhsWeightedProbe_sub_sq critical, term, differs]

/-- Quotienting preserves the stationary mean displacement of every
observable read through the quotient map. -/
theorem quotient_behavioralJumpMean (q : α → β) (hq : Function.Surjective q)
    (read : β → Observation.Behavior) {G : GrammarWeights}
    (critical : 4 * G.app * G.leafWeight ≤ 1) :
    (C.quotient q hq).behavioralJumpMean read G = C.behavioralJumpMean (read ∘ q) G := by
  simp only [behavioralJumpMean_eq_tsum_dirichlet _ _ critical, C.quotient_dirichlet,
    Function.comp_assoc]

end Hstar.ReversibleChain

namespace Hstar.Diffusion.GrammarWeights

open Observation.Behavior

/-- BOT and TOP disagree precisely on probes that are strict and can
converge somewhere. The identity probe is one such probe. -/
theorem infiniteMass_identity_le_extreme_distance {G : GrammarWeights}
    (critical : 4 * G.app * G.leafWeight ≤ 1) :
    G.infiniteMass .identity ≤ G.behavioralDist ⊥ (Top.top : Observation.Behavior) := by
  apply G.behavioralDist_ge_of_separator critical
  intro h
  have yes : lhsAccepts .identity (Top.top : Observation.Behavior) := by
    rw [lhsAccepts, Observation.Behavior.identity_apply]
    exact _root_.top_ne_bot
  have no : ¬ lhsAccepts .identity ⊥ := fun h => h (Observation.Behavior.identity_apply _)
  exact no (h.mpr yes)

end Hstar.Diffusion.GrammarWeights

namespace Hstar.Term

/-- A single edit in a leaf at the given depth, where the raw root has depth
zero and either application branch adds one. -/
inductive SingleLeafEditAt : ℕ → Term → Term → Prop
  | leaf {x y : Term} : x.IsLeaf → y.IsLeaf → x ≠ y → SingleLeafEditAt 0 x y
  | left {n : ℕ} {x y : Term} : SingleLeafEditAt n x y → (u : Term) →
      SingleLeafEditAt (n + 1) (.app x u) (.app y u)
  | right {n : ℕ} (u : Term) {x y : Term} : SingleLeafEditAt n x y →
      SingleLeafEditAt (n + 1) (.app u x) (.app u y)

theorem SingleLeafEditAt.singleLeafEdit {n : ℕ} {x y : Term} (h : SingleLeafEditAt n x y) :
    x.SingleLeafEdit y := by
  induction h with
  | leaf hx hy ne => exact .leaf ⟨hx, hy, ne⟩
  | left _ u ih => exact ih.left u
  | right u _ ih => exact ih.right u

theorem SingleLeafEditAt.depth_le_appCount {n : ℕ} {x y : Term} (h : SingleLeafEditAt n x y) :
    n ≤ x.appCount := by
  induction h with
  | leaf => exact Nat.zero_le _
  | left _ _ ih | right _ _ ih => simp only [appCount]; omega

/-- At any depth at least four, a single edit can retain the maximal
behavioral jump, from BOT to TOP. Adding syntax depth alone gives no
pointwise bound on the impact of an edit. -/
theorem exists_extreme_behavior_edit (n : ℕ) :
    ∃ x y : Term, SingleLeafEditAt (n + 4) x y ∧
      (Algebra.denote x : Observation.Behavior) = ⊥ ∧
      (Algebra.denote y : Observation.Behavior) = (Top.top : Observation.Behavior) := by
  induction n with
  | zero =>
    let x := Diffusion.GrammarWeights.wrap firstSelector .bottom .top
    let y := Diffusion.GrammarWeights.wrap secondSelector .bottom .top
    have head : SingleLeafEditAt 0 .s .k := .leaf trivial trivial (by decide)
    exact ⟨x, y, ((((head.left (.app .s .k)).left .k).left .bottom).left .top),
      (Algebra.reduces_sound (firstSelector_apply .bottom .top)).trans Observation.Behavior.denote_bottom,
      (Algebra.reduces_sound (secondSelector_apply .bottom .top)).trans Observation.Behavior.denote_top⟩
  | succ n ih =>
    obtain ⟨x, y, edit, hx, hy⟩ := ih
    refine ⟨.app .identity x, .app .identity y, ?_, ?_, ?_⟩
    · simpa only [Nat.add_right_comm n 1 4] using edit.right .identity
    · change Observation.Behavior.app (Algebra.denote .identity) (Algebra.denote x) = _
      rw [Observation.Behavior.identity_apply, hx]
    · change Observation.Behavior.app (Algebra.denote .identity) (Algebra.denote y) = _
      rw [Observation.Behavior.identity_apply, hy]

end Hstar.Term

namespace Hstar.Diffusion.GrammarWeights

open Observation.Behavior

/-- One proposed deep edit carries at most the reciprocal of twice the
number of available leaves, regardless of its behavioral jump. -/
theorem deep_leafProposal_le {α : Type*} (read : α → Term) {x y : α} {n : ℕ}
    (edit : Term.SingleLeafEditAt n (read x) (read y)) :
    leafProposal read x y ≤ (2 * (n + 1) : ℝ)⁻¹ := by
  rw [leafProposal, ite_eq_left (Term.mem_leafNeighbors.mpr edit.singleLeafEdit)]
  apply inv_anti₀ (by positivity)
  simp only [Term.leafChoices, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  gcongr
  exact_mod_cast edit.depth_le_appCount

/-- Contribution to stationary behavioral displacement from edits at depth
at least the given cutoff in the complete countable leaf walk. Rejections
contribute zero distance. -/
noncomputable def deepBehavioralJumpMean (G : GrammarWeights) (n : ℕ) : ℝ :=
  open scoped Classical in
  ∑' x : Term, ∑' y : Term,
    if ∃ k ≥ n, Term.SingleLeafEditAt k x y then
      G.infiniteLeafFlow x y * G.behavioralDist (Algebra.denote x) (Algebra.denote y)
    else 0

/-- The countable stationary contribution of deep edits is bounded by the
mass of syntax large enough to contain one, times the behavioral diameter. -/
theorem deepBehavioralJumpMean_le {G : GrammarWeights} (critical : 4 * G.app * G.leafWeight ≤ 1)
    (n : ℕ) :
    G.deepBehavioralJumpMean n ≤
      G.probeMass (fun x => n ≤ x.appCount) * G.behavioralDist ⊥ (Top.top : Observation.Behavior) := by
  classical
  let := G.behavioralMetric critical
  let diameter := G.behavioralDist ⊥ (Top.top : Observation.Behavior)
  have diamNonneg : 0 ≤ diameter :=
    dist_nonneg (x := (⊥ : Observation.Behavior)) (y := Top.top)
  let step (x y : Term) :=
    if ∃ k ≥ n, Term.SingleLeafEditAt k x y then
      G.infiniteLeafFlow x y * G.behavioralDist (Algebra.denote x) (Algebra.denote y)
    else 0
  have nonneg (x y : Term) : 0 ≤ step x y := by
    unfold step
    split
    · exact mul_nonneg (G.infiniteLeafFlow_nonneg (critical := critical) x y)
        (dist_nonneg (x := (Algebra.denote x : Observation.Behavior)) (y := Algebra.denote y))
    · exact le_rfl
  have bound (x y : Term) : step x y ≤ G.infiniteLeafFlow x y * diameter := by
    unfold step
    split
    · exact mul_le_mul_of_nonneg_left (G.behavioralDist_le_extremes critical _ _)
        (G.infiniteLeafFlow_nonneg (critical := critical) x y)
    · exact mul_nonneg (G.infiniteLeafFlow_nonneg (critical := critical) x y) diamNonneg
  have rowSum (x : Term) : Summable (step x) :=
    Summable.of_nonneg_of_le (nonneg x) (bound x) ((G.infiniteLeafFlow_summable x).mul_right diameter)
  have rowBound (x : Term) :
      (∑' y, step x y) ≤
        @ite ℝ (n ≤ x.appCount) (Classical.propDecidable _) (G.infiniteMass x) 0 * diameter := by
    by_cases hx : n ≤ x.appCount
    · rw [ite_eq_left hx]
      calc
        _ ≤ ∑' y, G.infiniteLeafFlow x y * diameter :=
          (rowSum x).tsum_le_tsum (bound x) ((G.infiniteLeafFlow_summable x).mul_right diameter)
        _ = (∑' y, G.infiniteLeafFlow x y) * diameter := tsum_mul_right
        _ ≤ _ := mul_le_mul_of_nonneg_right (G.infiniteLeafFlow_row_le x) diamNonneg
    · have no (y : Term) : ¬ ∃ k ≥ n, Term.SingleLeafEditAt k x y :=
        fun ⟨_, hk, edit⟩ => hx (hk.trans edit.depth_le_appCount)
      simp [step, hx, no]
  have tails := (G.summable_probeMass critical (fun x => n ≤ x.appCount)).mul_right diameter
  change (∑' x, ∑' y, step x y) ≤ G.probeMass (fun x => n ≤ x.appCount) * diameter
  rw [GrammarWeights.probeMass, ← tsum_mul_right]
  exact (Summable.of_nonneg_of_le (fun x => tsum_nonneg (nonneg x)) rowBound tails).tsum_le_tsum rowBound tails

end Hstar.Diffusion.GrammarWeights
