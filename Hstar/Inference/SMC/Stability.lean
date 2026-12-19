module

public import Hstar.Inference.SMC.Growing
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Bound
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Maintaining an error tolerance over repeated observations

A transition contracts the oscillation of tests when it maps every unit
interval test into an interval of a given smaller length. This suffices
for a posterior error bound expressed using the approximate evidence.
-/

@[expose] public section

namespace Hstar.Inference.SMC.Growing

variable {I : Type*} {p q l g f : I → ℝ} {d e η : ℝ} {K : (I → ℝ) → I → ℝ}

/-- Oscillation contraction in affine form. -/
def Contracts (K : (I → ℝ) → I → ℝ) (d : ℝ) : Prop :=
  ∀ f, Test f → ∃ (a : ℝ) (h : I → ℝ), Test h ∧ ∀ i, K f i = a + d * h i

/-- A state-independent refresh with probability a leaves at most
1-a of the input oscillation. The refresh law need not be evaluated
to use the bound. -/
theorem refresh_contracts (a : ℝ) (R : (I → ℝ) → ℝ) (T : (I → ℝ) → I → ℝ)
    (valid : ∀ f, Test f → Test (T f)) :
    Contracts (fun f i => a * R f + (1 - a) * T f i) (1 - a) :=
  fun f hf => ⟨a * R f, T f, valid f hf, fun _ => rfl⟩

/-- Each additional transition multiplies the coefficient by d. -/
theorem Contracts.iterate (h : Contracts K d)
    (aff : ∀ (a b : ℝ) (f : I → ℝ) (i : I), K (fun j => a + b * f j) i = a + b * K f i)
    (n : ℕ) : Contracts K^[n] (d ^ n) := by
  induction n with
  | zero =>
    intro f hf
    exact ⟨0, f, hf, fun _ => by simp⟩
  | succ n ih =>
    intro f hf
    obtain ⟨a, u, hu, eu⟩ := ih f hf
    obtain ⟨b, v, hv, ev⟩ := h u hu
    refine ⟨a + d ^ n * b, v, hv, fun i => ?_⟩
    rw [Function.iterate_succ_apply', funext eu, aff, ev, pow_succ]
    ring

private theorem affine (hp : Measure p) (hl : Test l) (zp : 0 < mass p l)
    (hf : Test f) (a b : ℝ) :
    bayes p l (fun i => a + b * f i) = a + b * bayes p l f := by
  have h : mass p (l * fun i => a + b * f i) = mass p l * a + mass p (l * f) * b := by
    unfold mass
    rw [← (hp.weight hl).tsum_mul_right, ← (hp.weight (hl.mul hf)).tsum_mul_right,
      ← ((hp.weight hl).mul_right a).tsum_add ((hp.weight (hl.mul hf)).mul_right b)]
    exact tsum_congr fun i => by simp only [Pi.mul_apply]; ring
  unfold bayes
  rw [h]
  field_simp

/-- The approximate evidence suffices to pick a transition budget.
Stationarity on the reference law is essential for this argument. -/
theorem contracted_error (hp : Measure p) (hq : Measure q) (hl : Test l) (hg : Test g)
    (zp : 0 < mass p l) (zq : 0 < mass q g) (close : Close p q e)
    (err : mass q (fun i => |l i - g i|) ≤ η) (hd : 0 ≤ d) (hk : Contracts K d)
    (stationary : ∀ f, Test f → bayes p l (K f) = bayes p l f) (hf : Test f) :
    |bayes p l f - bayes q g (K f)| ≤ d * (e + η) / mass q g := by
  obtain ⟨a, h, hh, eq⟩ := hk f hf
  rw [← stationary f hf, funext eq, affine hp hl zp hh, affine hq hg zq hh,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hd, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (empirical_error hp hq hl hg zp zq close err hh) hd

/-- One common tolerance at all times. Each observation may choose its
own contraction coefficient, score accuracy and rounding budget. -/
theorem Track.uniform {P Q L G : ℕ → I → ℝ} {init : ℝ} {score rounding c : ℕ → ℝ}
    {T : ℕ → (I → ℝ) → I → ℝ} (h : Track P Q L G init score rounding T)
    (start : init ≤ e) (hd : ∀ k, 0 ≤ c k) (hk : ∀ k, Contracts (T k) (c k))
    (stat : ∀ k f, Test f → bayes (P k) (L k) (T k f) = bayes (P k) (L k) f)
    (tune : ∀ k, c k * (e + score k) ≤ (e - rounding k) * mass (Q k) (G k)) :
    ∀ k, Close (P k) (Q k) e := by
  intro k
  induction k with
  | zero => exact fun f hf => (h.initial f hf).trans start
  | succ k ih =>
    intro f hf
    rw [h.step k f hf]
    have b := contracted_error (h.ref k) (h.approx k) (h.literal k) (h.estimated k)
      (h.evidence k) (h.retained k) ih (h.error k) (hd k) (hk k) (stat k) hf
    exact (abs_sub_le _ _ _).trans ((add_le_add (b.trans
      ((div_le_iff₀ (h.retained k)).mpr (tune k))) (h.move k f hf)).trans_eq (sub_add_cancel _ _))

end Hstar.Inference.SMC.Growing
