module

import Hstar.Diffusion.Quadratic.Confinement
public import Hstar.Diffusion.Quadratic.PredicateSKJ
public import Hstar.Diffusion.Quadratic.InformationCapacity
import Hstar.Diffusion.Quadratic.ExpMoment
import Hstar.Diffusion.Quadratic.TwoOpCriticalSurface

/-!
# Transferring criticality-learning results to `SKJ / H*`

Instantiates the general exponential-moment, mutual-information capacity, and
two-operation re-entrant subcriticality theorems directly on any ordered
combinatory algebra `skjAlgebra D` (including `Observation.Behavior` for
`SKJ / H*`):

1. `SKJEvent.expMoment` and `SKJEvent.mutualInfo_cap`: every `SKJEvent`-certified
   subcritical grammar yields uniform exponential minimal-size moments and
   uniformly bounded learnable mutual information.
2. `skj_reentrant_subcritical` and `skj_join_only_subcritical`: whenever
   `G.generators.mass .top > 0` and `θ = G.operations.mass .join > 0`, every
   grammar with `1 / (1 + θ^2) ≤ G.p < 1` (and every `p ∈ (0, 1)` when `θ = 1`)
   is certified subcritical on `skjAlgebra D` with bounded entropy and a
   convergent finite-entropy limiting probability law.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Hstar.Algebra Filter Topology
open scoped BigOperators

section SKJEventTransfers

variable {D : Type} [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D]
variable (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top) (hb : ∀ x : D, (⊥ : D) ⬝ x = ⊥)

/-- Every `SKJEvent`-certified subcritical grammar on a generated ordered combinatory algebra
admits a uniform exponential moment `sup_n E[s ^ minSize x] < ∞` (`s > 1`). -/
theorem SKJEvent.expMoment (G : Grammar SKJGen SKJOp) {N : ℕ} {v : SKJEvent → ℝ}
    (hv : (SKJEvent.table ht hb).Floors G N v) (k : ℕ) (hg : Generated (skjAlgebra D))
    (hs : PredicateTable.rate G SKJEvent.l SKJEvent.r
      ((SKJEvent.table ht hb).iter G v k) < 1) :
    ∃ s : ℝ, 1 < s ∧ ∃ C : ℝ, ∀ n,
      (evolve G (skjAlgebra D) n).expect (fun x => s ^ (minSize (skjAlgebra D) hg x)) ≤ C := by
  have : Finite SKJOp := Finite.of_surjective (fun b : Bool => if b then SKJOp.app else .join)
    (by rintro (_ | _) <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩)
  exact (SKJEvent.erasers ht hb).expMoment ((SKJEvent.table ht hb).iter_sound G hv k) hg hs

/-- Every `SKJEvent`-certified subcritical grammar caps mutual information `I(X; Y)` uniformly
over time and over all finite observation channels `K`. -/
theorem SKJEvent.mutualInfo_cap {Y : Type} [Fintype Y]
    (G : Grammar SKJGen SKJOp) {N : ℕ} {v : SKJEvent → ℝ}
    (hv : (SKJEvent.table ht hb).Floors G N v) (k : ℕ) (hp : 0 < G.p) (hl : G.p < 1)
    (hs : PredicateTable.rate G SKJEvent.l SKJEvent.r
      ((SKJEvent.table ht hb).iter G v k) < 1) :
    ∃ C : ℝ, ∀ (n : ℕ) (K : D → Y → ℝ),
      (∀ x y, 0 ≤ K x y) → (∀ x, ∑ y : Y, K x y = 1) →
      mutualInfo (evolve G (skjAlgebra D) n) K ≤ C :=
  mutualInfo_evolve_le_of_boundedEntropy (SKJEvent.certify ht hb G hv k hp hl hs).1

end SKJEventTransfers

section SKJReentrant

variable {D : Type} [SemilatticeSup D] [BoundedOrder D] [Hstar.OrderedAlgebra D]

/-- Minimal 2-event predicate table tracking only `empty` and `{TOP}` on `skjAlgebra D`. -/
private def topTable (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top) :
    PredicateTable (skjAlgebra D) Bool where
  event b := if b then {Top.top} else ∅
  gen b g := b && (g == SKJGen.top)
  rule b op :=
    if b then
      match op with
      | .app => .left true
      | .join => .either true true
    else .miss
  gen_sound b g h := by
    cases b <;> cases g <;> first | contradiction | simp [skjAlgebra]
  valid b op := by cases b <;> cases op <;> trivial
  sound b op x y h := by
    cases b
    · cases op <;> contradiction
    · cases op
      · simp only [Gate.hits, ↓reduceIte, Set.mem_singleton_iff] at h
        subst x; simp [skjAlgebra, ht]
      · simp only [Gate.hits, ↓reduceIte, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl <;> simp [skjAlgebra]

private def topL : SKJOp → Bool
  | .app => true
  | .join => true

private def topR : SKJOp → Bool
  | .app => false
  | .join => true

private theorem topErasers (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top) :
    (topTable ht).Erasers topL topR where
  left op x hx := by
    cases op
    · simp only [topTable, topL, ↓reduceIte, Set.mem_singleton_iff] at hx
      subst x; intro y z; simp [skjAlgebra, ht]
    · simp only [topTable, topL, ↓reduceIte, Set.mem_singleton_iff] at hx
      subst x; intro y z; simp [skjAlgebra]
  right op y hy := by
    cases op
    · simp [topTable, topR] at hy
    · simp only [topTable, topR, ↓reduceIte, Set.mem_singleton_iff] at hy
      subst y; intro x z; simp [skjAlgebra]

private theorem topTable_zero_floors (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top)
    (G : Grammar SKJGen SKJOp) :
    (topTable ht).Floors G 0 (fun _ => 0) :=
  fun _ => ⟨le_rfl, fun _ _ => (Law.prob_bounds _ _).1⟩

private theorem skjOp_expect (u : Law SKJOp) (f : SKJOp → ℝ) :
    u.expect f = u.mass .app * f .app + u.mass .join * f .join := by
  have : Fintype SKJOp := Fintype.ofEquiv Bool
    ⟨fun b => if b then .app else .join, fun op => match op with | .app => true | .join => false,
     fun b => by cases b <;> rfl, fun op => by cases op <;> rfl⟩
  obtain ⟨S, hS⟩ := u.finite_sum
  have hsub : S ⊆ ({.app, .join} : Finset SKJOp) := by
    intro op _; cases op <;> simp
  rw [hS {.app, .join} hsub]
  simp

private theorem skjOp_mass_sum (u : Law SKJOp) :
    u.mass .app + u.mass .join = 1 := by
  have h1 := u.expect_const 1
  rw [skjOp_expect] at h1
  linarith

private theorem topTable_iter_false (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top)
    (G : Grammar SKJGen SKJOp) (k : ℕ) :
    (topTable ht).iter G (fun _ => 0) k false = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [PredicateTable.iter, PredicateTable.update, ih]
    have hgen : G.generators.expect (fun a => if (topTable ht).gen false a then (1 : ℝ) else 0) = 0 := by
      simp [topTable]
    have hop : G.operations.expect (fun b =>
        Gate.eval ((topTable ht).iter G (fun _ => 0) k) ((topTable ht).rule false b)) = 0 := by
      simp [topTable, Gate.eval]
    rw [hgen, hop]
    simp

private theorem topTable_rate_eq (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top)
    (G : Grammar SKJGen SKJOp) (k : ℕ) :
    PredicateTable.rate G topL topR ((topTable ht).iter G (fun _ => 0) k) =
      twoOpRate G.p (G.operations.mass .join) ((topTable ht).iter G (fun _ => 0) k true) := by
  unfold PredicateTable.rate twoOpRate
  rw [skjOp_expect, skjOp_expect]
  simp only [topL, topR, topTable_iter_false]
  have hsum := skjOp_mass_sum G.operations
  have happ : G.operations.mass .app = 1 - G.operations.mass .join := by linarith
  rw [happ]
  ring

private theorem topTable_iter_true_step (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top)
    (G : Grammar SKJGen SKJOp) (k : ℕ) :
    let t := (topTable ht).iter G (fun _ => 0) k true
    let θ := G.operations.mass .join
    let m₀ := G.generators.mass .top
    (topTable ht).iter G (fun _ => 0) (k + 1) true =
      max t ((1 - G.p) * m₀ + G.p * (1 - θ) * t + G.p * θ * (2 * t - t ^ 2)) := by
  intro t θ m₀
  simp only [PredicateTable.iter, PredicateTable.update]
  congr 1
  have hgen : G.generators.expect (fun a => if (topTable ht).gen true a then (1 : ℝ) else 0) = m₀ := by
    dsimp [m₀, Law.mass, topTable]
    congr 1; funext a
    cases a <;> simp
  have hop : G.operations.expect (fun b =>
      Gate.eval ((topTable ht).iter G (fun _ => 0) k) ((topTable ht).rule true b)) =
      (1 - θ) * t + θ * (2 * t - t ^ 2) := by
    rw [skjOp_expect]
    have hsum := skjOp_mass_sum G.operations
    have happ : G.operations.mass .app = 1 - θ := by dsimp [θ]; linarith
    have hr_app : (topTable ht).rule true .app = .left true := rfl
    have hr_join : (topTable ht).rule true .join = .either true true := rfl
    rw [hr_app, hr_join, happ]
    simp only [Gate.eval]
    change (1 - θ) * t + θ * (1 - (1 - t) * (1 - t)) = (1 - θ) * t + θ * (2 * t - t ^ 2)
    ring
  rw [hgen, hop]
  ring

/-- Convergence of the cold-started `TOP`-floor iteration on `skjAlgebra D` to `twoOpTopMass`. -/
private theorem topTable_iter_tendsto (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top)
    (G : Grammar SKJGen SKJOp) (hp0 : 0 < G.p) (hp1 : G.p < 1)
    (hθ0 : 0 < G.operations.mass .join)
    (hm0 : 0 < G.generators.mass .top) (hm1 : G.generators.mass .top < 1) :
    Tendsto (fun k => (topTable ht).iter G (fun _ => 0) k true) atTop
      (𝓝 (twoOpTopMass G.p (G.operations.mass .join) (G.generators.mass .top))) := by
  let θ := G.operations.mass .join
  let m₀ := G.generators.mass .top
  let tSeq : ℕ → ℝ := fun k => (topTable ht).iter G (fun _ => 0) k true
  have hmono : Monotone tSeq := fun i j hij =>
    (topTable ht).iter_mono G (fun _ => 0) hij true
  have hbdd : BddAbove (Set.range tSeq) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ((topTable ht).iter_sound G (topTable_zero_floors ht G) k).le_one true
  let L := ⨆ k, tSeq k
  have hL_tend : Tendsto tSeq atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hθ1 : θ ≤ 1 := by
    have := skjOp_mass_sum G.operations
    have := G.operations.mass_nonneg .app
    dsimp [θ]; linarith
  have hstep_le : ∀ k, (1 - G.p) * m₀ + G.p * (1 - θ) * tSeq k +
      G.p * θ * (2 * tSeq k - (tSeq k) ^ 2) ≤ tSeq (k + 1) := fun k => by
    have h := topTable_iter_true_step ht G k
    exact le_trans (le_max_right _ _) h.symm.le
  -- Also `tSeq k ≤ twoOpTopMass G.p θ m₀` by induction!
  have ⟨ht_pos, ht_lt1, ht_stat⟩ := twoOpTopMass_spec hp0 hp1 hθ0 hm0 hm1
  have hle_star : ∀ k, tSeq k ≤ twoOpTopMass G.p θ m₀ := by
    intro k
    induction k with
    | zero => exact ht_pos.le
    | succ k ih =>
      have h := topTable_iter_true_step ht G k
      change tSeq (k + 1) ≤ twoOpTopMass G.p θ m₀
      rw [show tSeq (k + 1) = max (tSeq k) ((1 - G.p) * m₀ + G.p * (1 - θ) * tSeq k +
        G.p * θ * (2 * tSeq k - (tSeq k) ^ 2)) from h]
      apply max_le ih
      have htk0 : 0 ≤ tSeq k := ((topTable ht).iter_sound G (topTable_zero_floors ht G) k true).1
      have htk1 : tSeq k ≤ 1 := ((topTable ht).iter_sound G (topTable_zero_floors ht G) k).le_one true
      have hquad_mono : 2 * tSeq k - (tSeq k) ^ 2 ≤
          2 * twoOpTopMass G.p θ m₀ - (twoOpTopMass G.p θ m₀) ^ 2 := by
        nlinarith
      have hlin_mono : G.p * (1 - θ) * tSeq k ≤ G.p * (1 - θ) * twoOpTopMass G.p θ m₀ :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg hp0.le (by linarith))
      have hq_mono : G.p * θ * (2 * tSeq k - (tSeq k) ^ 2) ≤
          G.p * θ * (2 * twoOpTopMass G.p θ m₀ - (twoOpTopMass G.p θ m₀) ^ 2) :=
        mul_le_mul_of_nonneg_left hquad_mono (mul_nonneg hp0.le hθ0.le)
      unfold TwoOpStationary at ht_stat
      linarith
  have hL_le_star : L ≤ twoOpTopMass G.p θ m₀ := ciSup_le hle_star
  have hL_pos : 0 < L := by
    have h1 : (1 - G.p) * m₀ ≤ tSeq 1 := by
      have h := hstep_le 0
      have h0 : tSeq 0 = 0 := rfl
      rw [h0] at h; linarith
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hp1) hm0) (h1.trans (le_ciSup hbdd 1))
  have hL_ineq : (1 - G.p) * m₀ + G.p * (1 - θ) * L + G.p * θ * (2 * L - L ^ 2) ≤ L := by
    have h1 : Tendsto (fun k => (1 - G.p) * m₀ + G.p * (1 - θ) * tSeq k +
        G.p * θ * (2 * tSeq k - (tSeq k) ^ 2)) atTop
        (𝓝 ((1 - G.p) * m₀ + G.p * (1 - θ) * L + G.p * θ * (2 * L - L ^ 2))) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hL_tend)).add
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hL_tend).sub (hL_tend.pow 2))))
    exact le_of_tendsto_of_tendsto h1 ((tendsto_add_atTop_iff_nat 1).mpr hL_tend)
      (Eventually.of_forall hstep_le)
  have hL_eq : L = twoOpTopMass G.p θ m₀ := by
    apply le_antisymm hL_le_star
    by_contra hlt
    have hlt' : L < twoOpTopMass G.p θ m₀ := lt_of_not_ge hlt
    -- `f(L) ≥ 0` and `f(t*) = 0` with `0 < L < t*` is impossible!
    unfold TwoOpStationary at ht_stat
    have hfL : (1 - G.p) * m₀ ≤ G.p * θ * L ^ 2 + (1 - G.p - G.p * θ) * L := by linarith
    have hdiff : G.p * θ * (twoOpTopMass G.p θ m₀) ^ 2 + (1 - G.p - G.p * θ) * twoOpTopMass G.p θ m₀ -
        (G.p * θ * L ^ 2 + (1 - G.p - G.p * θ) * L) =
        (twoOpTopMass G.p θ m₀ - L) * (G.p * θ * (twoOpTopMass G.p θ m₀ + L) + (1 - G.p - G.p * θ)) := by
      ring
    have hfac_pos : 0 < G.p * θ * (twoOpTopMass G.p θ m₀ + L) + (1 - G.p - G.p * θ) := by
      have hmul : twoOpTopMass G.p θ m₀ * (G.p * θ * (twoOpTopMass G.p θ m₀ + L) + (1 - G.p - G.p * θ)) =
          (1 - G.p) * m₀ + G.p * θ * twoOpTopMass G.p θ m₀ * L := by linarith
      have hrhs : 0 < (1 - G.p) * m₀ + G.p * θ * twoOpTopMass G.p θ m₀ * L := by
        have : 0 < (1 - G.p) * m₀ := mul_pos (sub_pos.mpr hp1) hm0
        have : 0 ≤ G.p * θ * twoOpTopMass G.p θ m₀ * L := by positivity
        linarith
      exact pos_of_mul_pos_right (hmul ▸ hrhs) ht_pos.le
    have hprod_pos : 0 < (twoOpTopMass G.p θ m₀ - L) *
        (G.p * θ * (twoOpTopMass G.p θ m₀ + L) + (1 - G.p - G.p * θ)) :=
      mul_pos (sub_pos.mpr hlt') hfac_pos
    linarith
  rwa [← hL_eq]

/-- Re-entrant subcriticality on full `SKJ / H*` (`skjAlgebra D`):
whenever `G.generators.mass .top ∈ (0, 1)` and `θ = G.operations.mass .join > 0`,
every grammar with `1 / (1 + θ^2) ≤ G.p < 1` has bounded entropy and a convergent
finite-entropy limiting probability law. -/
theorem skj_reentrant_subcritical (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top)
    (G : Grammar SKJGen SKJOp) (hp1 : G.p < 1)
    (hθ0 : 0 < G.operations.mass .join)
    (hm0 : 0 < G.generators.mass .top) (hm1 : G.generators.mass .top < 1)
    (hp_hi : 1 / (1 + (G.operations.mass .join) ^ 2) ≤ G.p) :
    BoundedEntropy G (skjAlgebra D) ∧
    ∃ μ : D → ℝ, (∀ x, Tendsto (fun n => (evolve G (skjAlgebra D) n).mass x) atTop (𝓝 (μ x))) ∧
      HasSum μ 1 ∧ FiniteEntropy μ := by
  let θ := G.operations.mass .join
  let m₀ := G.generators.mass .top
  have hθ1 : θ ≤ 1 := by
    have := skjOp_mass_sum G.operations
    have := G.operations.mass_nonneg .app
    dsimp [θ]; linarith
  have hp0 : 0 < G.p := lt_of_lt_of_le (by positivity) hp_hi
  have ⟨ht_pos, _, ht_stat⟩ := twoOpTopMass_spec hp0 hp1 hθ0 hm0 hm1
  have hR_lt : twoOpRate G.p θ (twoOpTopMass G.p θ m₀) < 1 :=
    twoOp_reentrant_subcritical hp1 hθ0 hθ1 hm0 hp_hi ht_pos ht_stat
  have htend := topTable_iter_tendsto ht G hp0 hp1 hθ0 hm0 hm1
  have hRtend : Tendsto (fun k => PredicateTable.rate G topL topR
      ((topTable ht).iter G (fun _ => 0) k)) atTop
      (𝓝 (twoOpRate G.p θ (twoOpTopMass G.p θ m₀))) := by
    have hcont : Tendsto (fun k => twoOpRate G.p θ ((topTable ht).iter G (fun _ => 0) k true))
        atTop (𝓝 (twoOpRate G.p θ (twoOpTopMass G.p θ m₀))) := by
      unfold twoOpRate
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul htend))
    exact hcont.congr fun k => (topTable_rate_eq ht G k).symm
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hRtend).2 1 hR_lt).exists
  have : Finite SKJOp := Finite.of_surjective (fun b : Bool => if b then SKJOp.app else .join)
    (by rintro (_ | _) <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩)
  exact (topErasers ht).certify (topTable_zero_floors ht G) k hp0 hp1 hk

/-- Join-only global subcriticality on `skjAlgebra D`: when `G.operations.mass .join = 1`
and `G.generators.mass .top ∈ (0, 1)`, every `G.p ∈ (0, 1)` yields bounded entropy and a
convergent finite-entropy limiting law. -/
theorem skj_join_only_subcritical (ht : ∀ x : D, (Top.top : D) ⬝ x = Top.top)
    (G : Grammar SKJGen SKJOp) (hp0 : 0 < G.p) (hp1 : G.p < 1)
    (hθ : G.operations.mass .join = 1)
    (hm0 : 0 < G.generators.mass .top) (hm1 : G.generators.mass .top < 1) :
    BoundedEntropy G (skjAlgebra D) ∧
    ∃ μ : D → ℝ, (∀ x, Tendsto (fun n => (evolve G (skjAlgebra D) n).mass x) atTop (𝓝 (μ x))) ∧
      HasSum μ 1 ∧ FiniteEntropy μ := by
  by_cases hp_half : 1 / 2 ≤ G.p
  · exact skj_reentrant_subcritical ht G hp1 (by linarith) hm0 hm1 (by rw [hθ]; norm_num; exact hp_half)
  · have hlt : 2 * G.p < 1 := by linarith
    have hb := boundedEntropy_of_lt G (skjAlgebra D) hp0 hlt
    have hl := atomLimit_of_le G (skjAlgebra D) hlt.le
    have hsum : HasSum (lowerMass G (skjAlgebra D)) 1 := by
      simpa [retention, hlt.le] using lowerMass_hasSum G (skjAlgebra D)
    exact ⟨hb, lowerMass G (skjAlgebra D), hl, hsum, finiteEntropy_of_tendsto hl hb⟩

end SKJReentrant

end Hstar.Diffusion.Quadratic
