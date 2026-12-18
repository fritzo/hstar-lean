module

public import Hstar.Diffusion.Quadratic.Cut
import Hstar.Diffusion.Quadratic.Mass
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Total resolved mass and the lower limit at each atom
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

open Filter Topology

variable (G : Grammar A B) (M : Algebra A B X)

def resolved (n : ℕ) := cut G M n (fun _ => 1)

def retention : ℝ := if 2 * G.p ≤ 1 then 1 else (1 - G.p) / G.p

theorem resolved_succ (n : ℕ) :
    resolved G M (n+1) = 1 - G.p + G.p * (resolved G M n)^2 := by
  have hh := cut_mul G M n (fun _ => 1) (resolved G M n)
  simp only [one_mul] at hh
  unfold resolved at *
  rw [cut, Law.expect_const, mul_one]
  simp only [hh, Law.expect_const, sq]

theorem resolved_bounds (n : ℕ) : 0 ≤ resolved G M n ∧ resolved G M n ≤ 1 :=
  ⟨cut_nonneg G M n (fun _ => zero_le_one),
    (cut_le G M n (fun _ => zero_le_one)).trans_eq (Law.expect_const _ _)⟩

theorem retention_le_one : retention G ≤ 1 := by
  unfold retention
  split
  · exact le_rfl
  · next h => exact (div_le_iff₀ (by linarith : 0 < G.p)).mpr (by linarith)

theorem resolved_le (n : ℕ) : resolved G M n ≤ retention G := by
  unfold retention
  split
  · exact (resolved_bounds G M n).2
  · next h =>
    have hp : 0 < G.p := by linarith
    have he := div_mul_cancel₀ (1 - G.p) hp.ne'
    induction n with
    | zero => exact div_nonneg (sub_nonneg.mpr G.valid.2) hp.le
    | succ n ih =>
      rw [resolved_succ]
      have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (resolved_bounds G M n).1 ih 2) hp.le
      linarith [congrArg (fun x => x * ((1 - G.p) / G.p)) he]

theorem resolved_tendsto :
    Tendsto (resolved G M) atTop (𝓝 (retention G)) := by
  let t := ⨆ n, resolved G M n
  have ht : Tendsto (resolved G M) atTop (𝓝 t) :=
    tendsto_atTop_ciSup (cut_increasing G M fun _ => zero_le_one)
      ⟨1, by rintro _ ⟨n, rfl⟩; exact (resolved_bounds G M n).2⟩
  have hb : t ≤ retention G := le_of_tendsto ht (Eventually.of_forall (resolved_le G M))
  have hnext := (tendsto_add_atTop_iff_nat 1).mpr ht
  simp only [resolved_succ] at hnext
  have eq : t = 1 - G.p + G.p * t^2 := tendsto_nhds_unique hnext
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (ht.pow 2)))
  suffices t = retention G by rwa [← this]
  apply le_antisymm hb
  by_contra! hh
  have ht1 := hh.trans_le (retention_le_one G)
  have hm : G.p * t < 1 - G.p := by
    unfold retention at hh
    split at hh
    · by_cases hz : G.p = 0
      · simp [hz]
      · have hpos := lt_of_le_of_ne G.valid.1 (Ne.symm hz)
        linarith [mul_lt_mul_of_pos_left ht1 hpos]
    · next h => linarith [(lt_div_iff₀ (by linarith : 0 < G.p)).mp hh]
  linarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hm)]

/-- Sum of contributions already resolved at finite depths. -/
def lowerMass (x : X) : ℝ := ⨆ n, cut G M n (atom x)

theorem cut_atom_le (n : ℕ) (x : X) :
    cut G M n (atom x) ≤ (evolve G M n).mass x := cut_le G M n (atom_nonneg x)

private theorem bounded (x : X) : BddAbove (Set.range fun n => cut G M n (atom x)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (cut_atom_le G M n x).trans (Law.mass_le_one _ _)⟩

theorem cut_le_lowerMass (n : ℕ) (x : X) : cut G M n (atom x) ≤ lowerMass G M x :=
  le_ciSup (bounded G M x) n

theorem cut_tendsto (x : X) :
    Tendsto (fun n => cut G M n (atom x)) atTop (𝓝 (lowerMass G M x)) :=
  tendsto_atTop_ciSup (cut_increasing G M (atom_nonneg x)) (bounded G M x)

theorem lowerMass_nonneg (x : X) : 0 ≤ lowerMass G M x :=
  cut_le_lowerMass G M 0 x

theorem cut_finset (n : ℕ) (s : Finset X) :
    (∑ x ∈ s, cut G M n (atom x)) ≤ resolved G M n := by
  classical
  have he : cut G M n (fun y => if y ∈ s then 1 else 0) =
      ∑ x ∈ s, cut G M n (atom x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, ← ih, ← cut_add]
      congr 1
      funext y
      by_cases hy : y = x <;> simp [atom, hy, hx]
  rw [← he]
  exact cut_mono G M n fun _ => by split <;> simp

theorem lowerMass_hasSum : HasSum (lowerMass G M) (retention G) := by
  apply hasSum_of_isLUB_of_nonneg _ (lowerMass_nonneg G M)
  constructor
  · rintro _ ⟨s, rfl⟩
    exact le_of_tendsto (tendsto_finsetSum s fun x _ => cut_tendsto G M x)
      (Eventually.of_forall fun n => (cut_finset G M n s).trans (resolved_le G M n))
  · intro b hb
    apply le_of_tendsto (resolved_tendsto G M)
    apply Eventually.of_forall
    intro n
    obtain ⟨s, hs⟩ := cut_sum G M n (fun _ => 1) fun _ => zero_le_one
    simp only [mul_one] at hs
    exact hs.trans_le ((Finset.sum_le_sum fun x _ => cut_le_lowerMass G M n x).trans
      (hb (Set.mem_range_self s)))

end Hstar.Diffusion.Quadratic
