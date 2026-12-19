module

public import Hstar.Inference.MissingMass
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Discovery and delayed equality merges on discrete spaces

An exact class weight sums all representatives. Aggregating an incomplete
syntax cache supplies only a lower bound on that weight.
-/

@[expose] public noncomputable section

namespace Hstar.Inference.Discovery

variable {I J B : Type*} {w : I → ℝ}

/-- Push a summable measure through a class map. -/
def push (q : I → J) (w : I → ℝ) (j : J) : ℝ := ∑' i : {i // q i = j}, w i

theorem push_summable (q : I → J) (hw : Summable w) : Summable (push q w) :=
  ((Equiv.sigmaFiberEquiv q).summable_iff.mpr hw).sigma

theorem push_mass (q : I → J) (hw : Summable w) : ∑' j, push q w j = ∑' i, w i :=
  (((Equiv.sigmaFiberEquiv q).summable_iff.mpr hw).tsum_sigma.symm).trans
    ((Equiv.sigmaFiberEquiv q).tsum_eq w)

theorem push_nonneg (q : I → J) (pw : ∀ i, 0 ≤ w i) (j : J) : 0 ≤ push q w j :=
  tsum_nonneg fun _ => pw _

/-- The factor must be constant on each known class. -/
theorem push_factor (q : I → J) (w : I → ℝ) (f : J → ℝ) :
    push q (fun i => w i * f (q i)) = fun j => push q w j * f j := by
  funext j
  unfold push
  rw [← tsum_mul_right]
  exact tsum_congr fun i => by simp only [i.property]

theorem push_test (q : I → J) (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    (f : J → ℝ) (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 1) :
    ∑' j, push q w j * f j = ∑' i, w i * f (q i) := by
  have hs : Summable (fun i => w i * f (q i)) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (pw i) (hf _).1) (fun i => mul_le_of_le_one_right (pw i) (hf _).2) hw
  simpa only [push_factor] using push_mass q hs

/-- Provisional classes may be finer than true equality. For every
semantic test, normalization at either stage gives the same answer. -/
theorem delayed_merge (q : I → J) (r : J → B) (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    (f : B → ℝ) (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 1) :
    fullMean (push q w) (f ∘ r) = fullMean (push (r ∘ q) w) f := by
  unfold fullMean
  rw [push_test q hw pw (f ∘ r) (fun j => hf (r j)), push_test _ hw pw f hf,
    push_mass q hw, push_mass _ hw]
  rfl

/-- Exact class masses cover at least as much as the discovered syntax. -/
theorem missing_image [DecidableEq J] (q : I → J) (hw : Summable w)
    (pw : ∀ i, 0 ≤ w i) (s : Finset I) :
    missing (push q w) (s.image q) ≤ missing w s := by
  let f (j : J) : ℝ := if j ∈ s.image q then 1 else 0
  have hf (j : J) : f j ∈ Set.Icc (0 : ℝ) 1 := by unfold f; split <;> simp
  have hs : Summable (fun i => w i * f (q i)) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (pw i) (hf _).1) (fun i => mul_le_of_le_one_right (pw i) (hf _).2) hw
  rw [missing, missing, push_mass q hw]
  apply sub_le_sub_left
  calc
    _ = ∑ i ∈ s, w i * f (q i) := Finset.sum_congr rfl fun i hi => by
      rw [show f (q i) = 1 from ite_eq_left (Finset.mem_image_of_mem q hi), mul_one]
    _ ≤ ∑' i, w i * f (q i) := hs.sum_le_tsum s fun i _ => mul_nonneg (pw i) (hf _).1
    _ = ∑' j, push q w j * f j := (push_test q hw pw f hf).symm
    _ = _ := by
      rw [tsum_eq_sum (s := s.image q) (fun i hi => by simp only [f, ite_eq_right hi, mul_zero])]
      exact Finset.sum_congr rfl fun i hi => by simp only [f, ite_eq_left hi, mul_one]


/-- Merging classes cannot worsen the independent discovery curve when
both the proposal and the target are pushed forward exactly. -/
theorem iid_curve_le (q : I → J) (hw : Summable w) (pw : ∀ i, 0 ≤ w i)
    {g : I → ℝ} (hg : HasSum g 1) (pg : ∀ i, 0 ≤ g i) (n : ℕ) :
    ∑' j, push q w j * (1 - push q g j) ^ n ≤ ∑' i, w i * (1 - g i) ^ n := by
  have upper (j : J) : push q g j ≤ 1 :=
    ((push_summable q hg.summable).le_tsum j (fun k _ => push_nonneg q pg k)).trans_eq
      ((push_mass q hg.summable).trans hg.tsum_eq)
  have lower (i : I) : g i ≤ push q g (q i) :=
    (hg.summable.subtype (fun k => q k = q i)).le_tsum ⟨i, rfl⟩ (fun k _ => pg k)
  have h (j : J) : (1 - push q g j) ^ n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr (upper j)) _, pow_le_one₀ (sub_nonneg.mpr (upper j))
      (sub_le_self _ (push_nonneg q pg _))⟩
  rw [push_test q hw pw (fun j => (1 - push q g j) ^ n) h]
  have ss := Summable.of_nonneg_of_le (fun i => mul_nonneg (pw i) (h (q i)).1)
    (fun i => mul_le_of_le_one_right (pw i) (h (q i)).2) hw
  refine ss.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr (upper _)) (sub_le_sub_left (lower i) _) _) (pw i)) ?_
  have a (i : I) := sub_nonneg.mpr ((lower i).trans (upper _))
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (pw i) (pow_nonneg (a i) _))
    (fun i => mul_le_of_le_one_right (pw i) (pow_le_one₀ (a i) (sub_le_self _ (pg i)))) hw

end Hstar.Inference.Discovery
