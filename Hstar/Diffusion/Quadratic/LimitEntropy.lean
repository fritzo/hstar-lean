module

import Hstar.Diffusion.Quadratic.Mass
public import Hstar.Diffusion.Quadratic.Ground
public import Hstar.Diffusion.Quadratic.Limit
import Hstar.Diffusion.Quadratic.Escape

/-!
# Entropy of the limiting probability distribution
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

open Filter Topology

variable (G : Grammar A B) (M : Algebra A B X)

def FiniteEntropy (m : X → ℝ) : Prop := Summable (fun x => m x * -Real.log (m x))

variable {M}

theorem AtomLimit.pos (hl : AtomLimit G M) (h : Positive G) (hg : Generated M) (x : X) :
    0 < lowerMass G M x := by
  obtain ⟨k, hk⟩ := hg x
  obtain ⟨c, hc, hm⟩ := mass_eventually G h hk
  exact hc.trans_le (ge_of_tendsto (hl x) ((eventually_ge_atTop k).mono hm))

theorem limit_info_nonneg (x : X) : 0 ≤ -Real.log (lowerMass G M x) :=
  neg_nonneg.mpr (Real.log_nonpos (lowerMass_nonneg G M x)
    (le_of_tendsto (cut_tendsto G M x) (Eventually.of_forall fun n =>
      (cut_atom_le G M n x).trans (Law.mass_le_one _ _))))

theorem finiteEntropy_of_lt (h : Positive G) (hg : Generated M) (hp : 2 * G.p < 1) :
    FiniteEntropy (lowerMass G M) := by
  obtain ⟨C, hC⟩ := boundedEntropy_of_lt G M h.binary hp
  have hl := atomLimit_of_le G M hp.le
  apply summable_of_sum_le (c := C) (fun x =>
    mul_nonneg (lowerMass_nonneg G M x) (limit_info_nonneg G x))
  intro s
  apply le_of_tendsto (tendsto_finsetSum s fun x _ =>
    (hl x).mul (((hl x).log (hl.pos G h hg x).ne').neg))
  apply Eventually.of_forall
  intro n
  apply le_trans _ (hC n)
  let u := evolve G M n
  obtain ⟨r, hr⟩ := u.finite_sum
  classical
  unfold entropy
  rw [hr (s ∪ r) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x _ _ =>
    mul_nonneg (u.mass_nonneg x)
      (neg_nonneg.mpr (Real.log_nonpos (u.mass_nonneg x) (u.mass_le_one x)))

namespace Exterior

variable (E : Exterior M)

open Classical in
def info (x : X) : ℝ := if E.outside x then -Real.log (lowerMass G M x) else 0

theorem info_nonneg (x : X) : 0 ≤ E.info G x := by
  unfold info
  split
  · exact limit_info_nonneg G x
  · exact le_rfl

theorem info_le (x : X) : E.info G x ≤ -Real.log (lowerMass G M x) := by
  unfold info
  split
  · exact le_rfl
  · exact limit_info_nonneg G x

theorem limit_op (hl : AtomLimit G M) (b : B) (x y : X) (he : E.outside x ∨ E.outside y) :
    lowerMass G M (M.op b x y) =
      G.p * (G.operations.mass b * (lowerMass G M x * lowerMass G M y)) := by
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (hl (M.op b x y))
  simp only [evolve, E.mass_op _ _ b x y he] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.mul
    (tendsto_const_nhds.mul ((hl x).mul (hl y))))

private theorem info_op (hl : AtomLimit G M) (h : Positive G) (hg : Generated M)
    (a : X) (ha : E.outside a) (b : B) (x y : X) :
    E.info G x + E.info G y + atom a x * -Real.log G.p ≤ E.info G (M.op b x y) := by
  have hx := hl.pos G h hg x
  have hy := hl.pos G h hg y
  by_cases he : E.outside x ∨ E.outside y
  · have eq : E.info G (M.op b x y) = -Real.log (lowerMass G M (M.op b x y)) := by
      simp [info, E.closed b x y he]
    rw [eq, E.limit_op G hl b x y he,
      Real.log_mul h.binary.ne' (mul_pos (h.op b) (mul_pos hx hy)).ne',
      Real.log_mul (h.op b).ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne']
    have hb := Real.log_nonpos (h.op b).le (Law.mass_le_one _ _)
    have hp := Real.log_neg h.binary h.nullary
    unfold atom
    split <;> linarith [E.info_le G x, E.info_le G y]
  · have hxa : x ≠ a := by rintro rfl; exact he (Or.inl ha)
    simpa [info, atom, (not_or.mp he).1, (not_or.mp he).2, hxa] using
      E.info_nonneg G (M.op b x y)

private theorem cut_const (n : ℕ) (r : ℝ) :
    cut G M n (fun _ => r) = resolved G M n * r := by
  simpa only [one_mul, resolved] using cut_mul G M n (fun _ => 1) r

private theorem info_step (hl : AtomLimit G M) (h : Positive G) (hg : Generated M)
    (a : X) (ha : E.outside a) (n : ℕ) :
    G.p * (resolved G M n * (2 * cut G M n (E.info G) +
      cut G M n (atom a) * -Real.log G.p)) ≤ cut G M (n + 1) (E.info G) := by
  rw [cut]
  have h0 : 0 ≤ (reset G M).expect (E.info G) := by
    rw [← (reset G M).expect_const 0]
    exact Law.mono _ (E.info_nonneg G)
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2) h0)
    (mul_le_mul_of_nonneg_left ?_ h.binary.le)
  calc
    _ = G.operations.expect (fun _ => cut G M n fun x => cut G M n fun y =>
        E.info G x + E.info G y + atom a x * -Real.log G.p) := by
      have hc : ∀ f : X → ℝ, cut G M n (fun x => resolved G M n * f x) =
          cut G M n f * resolved G M n := by
        intro f
        simp only [mul_comm (resolved G M n), cut_mul]
      simp only [Law.expect_const, cut_add, cut_const, hc, cut_mul]
      ring
    _ ≤ _ := G.operations.mono fun b => cut_mono G M n fun x =>
      cut_mono G M n fun y => E.info_op G hl h hg a ha b x y

theorem infiniteEntropy (h : Positive G) (hg : Generated M) (hp : 2 * G.p = 1)
    (a : X) (ha : E.outside a) : ¬ FiniteEntropy (lowerMass G M) := by
  intro hf
  have hl := atomLimit_of_le G M hp.le
  let J := fun n => cut G M n (E.info G)
  have hb : BddAbove (Set.range J) := by
    refine ⟨∑' x, lowerMass G M x * -Real.log (lowerMass G M x), ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨s, hs⟩ := cut_sum G M n (E.info G) (E.info_nonneg G)
    apply hs.trans_le
    apply le_trans _ (Summable.sum_le_tsum s
      (fun x _ => mul_nonneg (lowerMass_nonneg G M x) (limit_info_nonneg G x)) hf)
    exact Finset.sum_le_sum fun x _ => mul_le_mul (cut_le_lowerMass G M n x)
      (E.info_le G x) (E.info_nonneg G x) (lowerMass_nonneg G M x)
  let L := ⨆ n, J n
  have ht : Tendsto J atTop (𝓝 L) := tendsto_atTop_ciSup (cut_increasing G M (E.info_nonneg G)) hb
  have hr : Tendsto (resolved G M) atTop (𝓝 1) := by
    simpa [retention, hp] using resolved_tendsto G M
  have he : G.p * (1 * (2 * L + lowerMass G M a * -Real.log G.p)) ≤ L :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hr.mul ((tendsto_const_nhds.mul ht).add
      ((cut_tendsto G M a).mul tendsto_const_nhds)))) ((tendsto_add_atTop_iff_nat 1).mpr ht)
      (Eventually.of_forall (E.info_step G hl h hg a ha))
  have hpos := mul_pos h.binary (mul_pos (hl.pos G h hg a)
    (neg_pos.mpr (Real.log_neg h.binary h.nullary)))
  linarith [congrArg (fun x => x * L) hp]

end Exterior

theorem Presentation.critical_limit [Finite A] [Finite B] [Infinite X] (P : Presentation M)
    (h : Positive G) (hp : 2 * G.p = 1) :
    AtomLimit G M ∧ HasSum (lowerMass G M) 1 ∧ ¬ FiniteEntropy (lowerMass G M) := by
  obtain ⟨E, he⟩ := P.hasExterior
  obtain ⟨x, hx⟩ := (ball_finite M P.radius).exists_notMem
  exact ⟨(limit_of_le G M hp.le).1, (limit_of_le G M hp.le).2,
    E.infiniteEntropy G h P.generated hp x (he x hx)⟩

theorem free_critical_limit (h : Positive G) (hp : 2 * G.p = 1) :
    AtomLimit G (free A B) ∧ HasSum (lowerMass G (free A B)) 1 ∧
      ¬ FiniteEntropy (lowerMass G (free A B)) := by
  let := free_infinite G
  obtain ⟨x⟩ := (inferInstance : Nonempty (Expr A B))
  exact ⟨(limit_of_le G _ hp.le).1, (limit_of_le G _ hp.le).2,
    (freeExterior A B).infiniteEntropy G h free_generated hp x trivial⟩

end Hstar.Diffusion.Quadratic
