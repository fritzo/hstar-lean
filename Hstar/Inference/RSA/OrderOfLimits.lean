module

public import Hstar.Inference.RSA.Listener
import Hstar.Inference.Discrete

/-!
# Noncommuting limits for symmetric listeners

Approach the mixed literal table from the side favoring the opposite
convention. Each fixed-depth listener approaches the mixed table, yet
each fixed starting point converges in depth to the opposite convention.
-/

@[expose] public section

open Filter Topology

namespace Hstar.Inference.RSA

private theorem condition_twoWorld (p : ℝ) :
    Discrete.condition (fun _ => 1) (twoWorld p) = twoWorld p := by
  funext i j
  have h : ∑' k, (1 : ℝ) * twoWorld p k j = 1 := by
    cases j <;> simp [tsum_fintype, twoWorld]
  rw [Discrete.condition, h, div_one, one_mul]

/-- For every rationality above one the two iterated limits differ, even
with strictly positive two-by-two starting tables and uniform weights. -/
theorem noncommuting_limits {r : ℝ} (hr : 1 < r) :
    let F := listenerStep r (fun _ : Bool => 1) (fun _ : Bool => 1)
    ∃ L : ℕ → Bool → Bool → ℝ, (∀ n i j, 0 < L n i j) ∧
      (∀ k : ℕ, Tendsto (fun n => F^[k] (L n)) atTop (𝓝 (twoWorld (1 / 2)))) ∧
      (∀ n, Tendsto (fun k : ℕ => F^[k] (L n)) atTop (𝓝 (twoWorld 0))) ∧
      twoWorld 0 ≠ twoWorld (1 / 2) := by
  intro F
  let t (n : ℕ) := 1 - (1 / 2 : ℝ) ^ (n + 1)
  have ht (n : ℕ) : 0 < t n :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
  have hu (n : ℕ) : t n < 1 := sub_lt_self _ (by positivity)
  have lim : Tendsto t atTop (𝓝 1) := by
    have l := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa [t, Function.comp_def] using l.const_sub 1
  let p (n : ℕ) := t n / (1 + t n)
  have hp (n : ℕ) : 0 < p n := div_pos (ht n) (by have := ht n; positivity)
  have hq (n : ℕ) : p n < 1 :=
    (div_lt_one (by have := ht n; positivity)).mpr (lt_add_of_pos_left _ zero_lt_one)
  have lp : Tendsto p atTop (𝓝 (1 / 2)) := by
    simpa only [p, Pi.div_def, one_add_one_eq_two] using lim.div (lim.const_add 1) (by norm_num)
  have pos (n : ℕ) (i j : Bool) : 0 < twoWorld (p n) i j := by
    unfold twoWorld
    split
    · exact hp n
    · exact sub_pos.mpr (hq n)
  have hr' := zero_lt_one.trans hr
  obtain ⟨_, fix, _, ne, _⟩ := twoWorld_fixed_points hr'
  refine ⟨fun n => twoWorld (p n), pos, ?_, fun n => (signaling_basins hr (ht n) (hu n)).1, ne⟩
  have h : Discrete.Scores (fun n => twoWorld (p n)) (twoWorld (1 / 2)) := by
    refine ⟨fun n i j => ⟨(pos n i j).le, ?_⟩, ?_, ?_⟩
    · unfold twoWorld
      split
      · exact (hq n).le
      · exact sub_le_self _ (hp n).le
    · intro i j
      unfold twoWorld
      split <;> norm_num
    · intro i j
      by_cases e : i = j
      · simpa only [twoWorld, e, ite_true] using lp
      · simpa only [twoWorld, e, ite_false] using lp.const_sub 1
  have m : Discrete.Approx (fun _ (_ : Bool) => (1 : ℝ)) (fun _ => 1) := by
    exact ⟨fun _ _ => zero_le_one, fun _ => (hasSum_fintype _).summable, (hasSum_fintype _).summable,
      fun _ => tendsto_const_nhds, tendsto_const_nhds⟩
  intro k
  have g := (Discrete.listener_limit hr' m m (fun _ => zero_lt_one)
    (fun _ => zero_lt_one) h k).point
  have eq : Discrete.step r (fun _ : Bool => 1) (fun _ : Bool => 1) = F :=
    funext fun _ => Discrete.step_finite r _
  have fixed : F^[k] (twoWorld (1 / 2)) = twoWorld (1 / 2) := (fix.iterate k).eq
  simp only [eq, condition_twoWorld, fixed] at g
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => g i j

end Hstar.Inference.RSA
