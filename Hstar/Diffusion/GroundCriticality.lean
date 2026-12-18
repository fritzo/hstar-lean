module

public import Hstar.Diffusion.GroundCongruence
import Hstar.Diffusion.FiberEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ground equations preserve the critical Rényi exponent

Outside the finite core of a ground presentation the probability of an
application factors exactly. The excess of a fractional power over the mass
must reproduce itself with an additional positive quadratic contribution.
-/

@[expose] public section

open Real Filter Topology

namespace Hstar.Diffusion.GroundPresentation

variable {α : Type} (Q : GroundPresentation α) (G : GrammarWeights)

noncomputable section

/-- Probability of a class after conditioning on a finite tree. -/
def mass (a : α) := ∑' t : Q.eval ⁻¹' {a}, G.infiniteMass t.val

variable (h : 4 * G.app * G.leafWeight = 1)
include h

theorem hasSum_mass : HasSum (Q.mass G) 1 :=
  ((G.summable_infiniteMass h.le).hasSum_iff.mpr
    (G.infiniteMass_sum h.le)).tsum_fiberwise Q.eval

theorem mass_pos (a : α) : 0 < Q.mass G a := by
  obtain ⟨t, rfl⟩ := Q.onto a
  have hp (u : Term) : 0 < G.infiniteMass u :=
    div_pos (G.weight_pos u) (G.totalWeight_pos h.le)
  exact ((G.summable_infiniteMass h.le).subtype (fun u => Q.eval u = Q.eval t)).tsum_pos
    (fun u => (hp u.val).le) ⟨t, rfl⟩ (hp t)

theorem mass_le_one (a : α) : Q.mass G a ≤ 1 := by
  have H := Q.hasSum_mass G h
  exact (H.summable.le_tsum a (fun x _ => (Q.mass_pos G h x).le)).trans_eq H.tsum_eq

theorem mass_app {a b : α} (ho : Q.outside a ∨ Q.outside b) :
    Q.mass G (Q.app a b) = 1 / 2 * (Q.mass G a * Q.mass G b) := by
  let T (x : α) := ↥(Q.eval ⁻¹' {x})
  let f : T a × T b → T (Q.app a b) := fun p =>
    ⟨.app p.1.val p.2.val, (Q.eval_app_iff ho _).mpr ⟨_, _, rfl, p.1.property, p.2.property⟩⟩
  have hi : Function.Injective f := by
    intro x y e
    have he := Term.app.inj (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext he.1) (Subtype.ext he.2)
  have hs : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨x, y, rfl, hx, hy⟩ := (Q.eval_app_iff ho t).mp ht
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  let w (x : α) (t : T x) := G.infiniteMass t.val
  have hw (x) : Summable (w x) := (G.summable_infiniteMass h.le).subtype _
  have hp (x) (t : T x) : 0 ≤ w x t :=
    (div_pos (G.weight_pos _) (G.totalWeight_pos h.le)).le
  have H := (hw a).mul_of_nonneg (hw b) (hp a) (hp b)
  change ∑' t, w (Q.app a b) t = 1 / 2 * ((∑' t, w a t) * ∑' t, w b t)
  rw [← (Equiv.ofBijective f ⟨hi, hs⟩).tsum_eq]
  have he : (∑' p : T a × T b, w a p.1 * w b p.2) = (∑' t, w a t) * ∑' t, w b t := by
    rw [H.tsum_prod]
    simp only [tsum_mul_left, tsum_mul_right]
  rw [← he, ← tsum_mul_left]
  apply tsum_congr
  intro p
  change G.infiniteMass (.app p.1.val p.2.val) = 1 / 2 *
    (G.infiniteMass p.1.val * G.infiniteMass p.2.val)
  unfold GrammarWeights.infiniteMass
  rw [GrammarWeights.weight]
  have ht := G.totalWeight_pos h.le
  field_simp
  nlinarith only [congrArg (fun z => z * G.weight p.1.val * G.weight p.2.val)
    (G.totalWeight_at_critical h)]


omit h in
private theorem excess_bound (m d : α → ℝ) (hm : HasSum m 1)
    (hd : Summable d) (hn : ∀ a, 0 ≤ d a)
    (hz : ∀ a, ¬Q.outside a → d a = 0)
    (hstep : ∀ a b, Q.outside a ∨ Q.outside b →
      (m a + d a) * (m b + d b) - m a * m b ≤ 2 * d (Q.app a b)) :
    (∑' a, d a) ≤ 0 := by
  classical
  have H (u : Finset α) :
      (∑ a ∈ u, (m a + d a)) ^ 2 - (∑ a ∈ u, m a) ^ 2 ≤ 2 * ∑' a, d a := by
    let f (p : α × α) := Q.app p.1 p.2
    let g (p : α × α) :=
      (m p.1 + d p.1) * (m p.2 + d p.2) - m p.1 * m p.2
    let v := (u ×ˢ u).filter fun p => Q.outside p.1 ∨ Q.outside p.2
    have hi : Set.InjOn f v := by
      intro p hp q _ he
      exact (Prod.ext_iff.mpr (Q.app_inj (Finset.mem_filter.mp hp).2 he.symm)).symm
    calc
      _ = ∑ p ∈ u ×ˢ u, g p := by
        simp only [g, Finset.sum_product, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, sq]
      _ = ∑ p ∈ v, g p := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hp hv
        have he : ¬(Q.outside p.1 ∨ Q.outside p.2) :=
          fun e => hv (Finset.mem_filter.mpr ⟨hp, e⟩)
        simp [g, hz _ (not_or.mp he).1, hz _ (not_or.mp he).2]
      _ ≤ ∑ p ∈ v, 2 * d (f p) :=
        Finset.sum_le_sum fun p hp => hstep _ _ (Finset.mem_filter.mp hp).2
      _ = 2 * ∑ a ∈ v.image f, d a := by rw [Finset.sum_image hi, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd.sum_le_tsum _ (fun a _ => hn a)) (by norm_num)
  have hm' : Tendsto (fun u : Finset α => ∑ a ∈ u, m a) atTop (𝓝 1) := hm
  have ht : Tendsto (fun u : Finset α => ∑ a ∈ u, (m a + d a)) atTop
      (𝓝 (1 + ∑' a, d a)) := hm.add hd.hasSum
  have he := le_of_tendsto' ((ht.pow 2).sub (hm'.pow 2)) H
  nlinarith

/-- A finite ground presentation with infinite quotient preserves the raw
critical exponent. This concerns powers of the marginalized class masses. -/
theorem summable_mass_rpow_iff [Infinite α] (s : ℝ) :
    Summable (fun a => Q.mass G a ^ s) ↔ 1 ≤ s := by
  classical
  have hm := Q.hasSum_mass G h
  have hp := Q.mass_pos G h
  have hu := Q.mass_le_one G h
  refine ⟨fun hs => ?_, fun h1 => hm.summable.of_nonneg_of_le
    (fun a => (rpow_pos_of_pos (hp a) _).le) fun a => ?_⟩
  · by_contra! h1
    let d (a : α) := if Q.outside a then Q.mass G a ^ s - Q.mass G a else 0
    have he (a) : Q.mass G a ≤ Q.mass G a ^ s := by
      simpa using rpow_le_rpow_of_exponent_ge (hp a) (hu a) h1.le
    have hn (a) : 0 ≤ d a := by
      unfold d
      split
      · exact sub_nonneg.mpr (he a)
      · exact le_rfl
    have hb (a) : Q.mass G a + d a ≤ Q.mass G a ^ s := by
      unfold d
      split <;> linarith [he a]
    have hd : Summable d := hs.of_nonneg_of_le hn fun a => by linarith [hp a, hb a]
    have hz : (∑' a, d a) ≤ 0 := by
      apply Q.excess_bound _ _ hm hd hn (fun a ha => by simp [d, ha])
      intro a b ho
      have hmul := mul_le_mul (hb a) (hb b) (add_nonneg (hp b).le (hn b))
        (rpow_pos_of_pos (hp a) s).le
      rw [← mul_rpow (hp a).le (hp b).le] at hmul
      have hx : d (Q.app a b) = Q.mass G (Q.app a b) ^ s - Q.mass G (Q.app a b) :=
        ite_eq_left (Q.outside_app ho)
      rw [hx, Q.mass_app G h ho, mul_rpow (by norm_num) (mul_pos (hp a) (hp b)).le]
      have hc : (1 : ℝ) / 2 ≤ (1 / 2 : ℝ) ^ s := by
        simpa using rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num) h1.le
      linarith only [hmul, mul_le_mul_of_nonneg_right hc
        (rpow_pos_of_pos (mul_pos (hp a) (hp b)) s).le]
    obtain ⟨a, ha⟩ := Q.exists_outside
    have ho : Q.outside a ∨ Q.outside a := .inl ha
    have hl : Q.mass G (Q.app a a) < 1 := by
      rw [Q.mass_app G h ho]
      linarith [mul_le_mul (hu a) (hu a) (hp a).le zero_le_one]
    have ht := hd.le_tsum (Q.app a a) (fun x _ => hn x)
    simp only [d, ite_eq_left (Q.outside_app ho)] at ht
    have hx := rpow_lt_rpow_of_exponent_gt (hp _) hl h1
    rw [rpow_one] at hx
    exact (sub_pos.mpr hx).not_ge (ht.trans hz)
  · simpa using rpow_le_rpow_of_exponent_ge (hp a) (hu a) h1

end
end Hstar.Diffusion.GroundPresentation
