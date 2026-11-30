module

public import Hstar.ProjectionArgumentErasure
public import Hstar.Head.CheckArity
import Hstar.DeflationCore

/-!
# Identity joined with any finite nonlinear function iteration

For every m ≥ 2, the greatest section of I joined with f ↦ f^m is the
one-argument BOT mask. One original generated pair covers every partner.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

def iterating : Nat → Behavior
  | 0 => app (Algebra.denote .k) (Algebra.denote .identity)
  | n + 1 => app (app (Algebra.denote .s) (Algebra.denote .b)) (iterating n)

theorem iterating_apply (n : Nat) (f : Behavior) : app (iterating n) f = power f n := by
  induction n with
  | zero => exact k_apply _ _
  | succ n ih =>
    change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .s) (Algebra.denote .b)) (iterating n)) f = _
    rw [Algebra.s_apply]
    change app (app (Algebra.denote .b) f) (app (iterating n) f) = _
    rw [ih]
    rfl

theorem iterating_headArity (n : Nat) : HeadArity (iterating (n + 1)) 1 1 := by
  intro f xs hxs
  cases xs with
  | nil => cases hxs
  | cons x xs =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hxs)
    subst xs
    refine ⟨[app (power f n) x], rfl, ?_⟩
    change app (app (iterating (n + 1)) f) x = app f (app (power f n) x)
    rw [iterating_apply, power, comp_apply]

theorem iterating_arrowExclusion (n : Nat) (hn : 2 ≤ n) : ArrowExclusion (iterating n) := by
  intro a b ha hb han hbn hadm
  obtain ⟨na, hna⟩ := constantFix_of_le_identity ha han
  obtain ⟨nb, hnb⟩ := constantFix_of_le_identity hb hbn
  let M := na + nb + 1
  have hM : 0 < M := by omega
  have hfb : ConstantFix b M := hnb.at_larger M (by omega)
  let f := power raise M
  let q := app (projectionArrow a b) f
  have hq (x : Behavior) : app q x = (app raise)^[M] (app a x) := by
    change app (app (projectionArrow a b) f) x = _
    rw [projectionArrow_apply]
    change app b (app (power raise M) (app a x)) = _
    rw [power_apply, hfb]
  have hi (k : Nat) (y : Behavior) :
      app (power q k) ((app raise)^[M] y) = (app raise)^[(k + 1) * M] y := by
    induction k with
    | zero => simp only [power, identity_apply, Nat.zero_add, Nat.one_mul]
    | succ k ih =>
      rw [power, comp_apply, ih, hq]
      have hL : na ≤ (k + 1) * M := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [(hna.at_larger ((k + 1) * M) hL) y, ← Function.iterate_add_apply]
      congr 1
      simp only [Nat.add_mul, Nat.one_mul]
      omega
  have hbound := (Algebra.admissible_iff (iterating n) (projectionArrow a b)).mp hadm f
  change app (iterating n) q ≤ f at hbound
  rw [iterating_apply] at hbound
  have heq : (n + 1) * M = M + M := by
    apply constant_spine_arity_eq
    intro y
    have hh := app_mono hbound (le_rfl : (app raise)^[M] y ≤ _)
    change app (power q n) ((app raise)^[M] y) ≤ app (power raise M) ((app raise)^[M] y) at hh
    rw [hi, power_apply, ← Function.iterate_add_apply] at hh
    exact hh
  have htwo : 2 * M = M + M := by omega
  have he : n + 1 = 2 := Nat.eq_of_mul_eq_mul_right hM (heq.trans htwo.symm)
  omega

theorem admissible_identity_iterating_iff (n : Nat) (hn : 2 ≤ n) (sec : Behavior) :
    Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ iterating n) sec ↔
      sec ≤ (constantMaskPair 1).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact admissible_identity_join_iff_of_arrow_exclusion _ (iterating_arrowExclusion _ hn) (iterating_headArity k) sec

theorem admissible_identity_iterating_le_generated (n : Nat) (hn : 2 ≤ n) {sec : Behavior}
    (h : Algebra.Admissible ((Algebra.denote .identity : Behavior) ⊔ iterating n) sec) :
    Algebra.pair ((Algebra.denote .identity : Behavior) ⊔ iterating n) sec ≤ generatedPairs := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact admissible_identity_join_le_generated_of_arrow_exclusion _ (iterating_arrowExclusion _ hn) (iterating_headArity k) h

end Hstar.Observation.Behavior
