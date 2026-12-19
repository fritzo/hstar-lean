module

public import Hstar.Inference.RSA.Listener

/-!
# Stability of recursive listeners under changes of both priors

A uniform bound on log odds in every column follows by propagating the
oscillations of the log weight errors through the two normalizations.
-/

@[expose] public section

namespace Hstar.Inference.RSA

variable {W U : Type*}

private theorem sub_bound {x y z t : W → ℝ} {d e : ℝ}
    (h : OscillationBound (fun i => x i - y i) d)
    (g : OscillationBound (fun i => z i - t i) e) :
    OscillationBound (fun i => (x i - z i) - (y i - t i)) (d + e) := by
  intro i j
  dsimp only
  rw [show x i - z i - (y i - t i) - (x j - z j - (y j - t j)) =
    (x i - y i - (x j - y j)) - (z i - t i - (z j - t j)) by ring]
  exact (abs_sub _ _).trans (add_le_add (h i j) (g i j))

variable [Fintype W] [Fintype U] [Nonempty U]
    {A : W → U → ℝ} {lo hi a b : ℝ} {p q : W → ℝ} {v s : U → ℝ}

/-- One step adds the world error and attenuates the utterance error once
and the incoming scaling error twice. -/
theorem update_perturbation (r : W) (hlo : 0 < lo)
    (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    (hp : OscillationBound (fun i => Real.log (p i) - Real.log (q i)) a)
    (hv : OscillationBound (fun j => Real.log (v j) - Real.log (s j)) b)
    {x y : W → ℝ} {d : ℝ} (hx : OscillationBound (fun i => x i - y i) d) :
    OscillationBound (fun i => update A p v r x i - update A q s r y i)
      (a + (1 - lo / hi) * (b + (1 - lo / hi) * d)) := by
  let : Nonempty W := ⟨r⟩
  have col := logSum_contracts (fun j i => A i j) hlo (fun j i => lower i j)
    (fun j i => upper i j) hx
  have row := logSum_contracts A hlo lower upper (sub_bound hv col)
  intro i j
  unfold update
  rw [show ∀ c d e f g h : ℝ, c - d - (e - f) - (g - d - (h - f)) =
    c - e - (g - h) by intros; ring]
  exact sub_bound hp row i j

/-- Log odds of two worlds at a single utterance. -/
noncomputable def logOdds (L : W → U → ℝ) (i j : W) (u : U) : ℝ :=
  Real.log (L i u) - Real.log (L j u)

omit [Fintype U] [Nonempty U] in
private theorem odds_scaled (pos : ∀ i j, 0 < A i j) (x : W → ℝ) (i j : W) (u : U) :
    logOdds (scaledListener A x) i j u =
      Real.log (A i u) - Real.log (A j u) + (x i - x j) := by
  let : Nonempty W := ⟨i⟩
  have h (w : W) := mul_pos (pos w u) (Real.exp_pos (x w))
  have den := Finset.sum_pos (s := Finset.univ) (fun w _ => h w) Finset.univ_nonempty
  unfold logOdds scaledListener
  rw [Real.log_div (h i).ne' den.ne', Real.log_div (h j).ne' den.ne',
    Real.log_mul (pos i u).ne' (Real.exp_pos _).ne',
    Real.log_mul (pos j u).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

/-- At rationality one, the same log odds error bound works for every
reasoning depth, starting from the two literal listeners. -/
theorem listener_uniform_error (r : W) (hlo : 0 < lo)
    (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) (pv : ∀ j, 0 < v j) (ps : ∀ j, 0 < s j)
    (hp : OscillationBound (fun i => Real.log (p i) - Real.log (q i)) a)
    (hv : OscillationBound (fun j => Real.log (v j) - Real.log (s j)) b)
    (n : ℕ) (i j : W) (u : U) :
    |logOdds ((listenerStep 1 p v)^[n] (scaledListener A (Real.log ∘ p))) i j u -
      logOdds ((listenerStep 1 q s)^[n] (scaledListener A (Real.log ∘ q))) i j u| ≤
      (a + (1 - lo / hi) * b) / (1 - (1 - lo / hi) ^ 2) := by
  let : Nonempty W := ⟨r⟩
  let c := 1 - lo / hi
  let D := (a + c * b) / (1 - c ^ 2)
  have pos (w : W) (z : U) := hlo.trans_le (lower w z)
  have lh := (lower i u).trans (upper i u)
  have hh := hlo.trans_le lh
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_one hh).mpr lh)
  have hlt : c < 1 := sub_lt_self _ (div_pos hlo hh)
  have hd : 0 < 1 - c ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hc zero_le_one).mpr hlt |>.trans_eq (one_pow 2))
  have ha := (abs_nonneg _).trans (hp i i)
  have hb := (abs_nonneg _).trans (hv u u)
  have hD : 0 ≤ D := div_nonneg (add_nonneg ha (mul_nonneg hc hb)) hd.le
  have eq : a + c * (b + c * D) = D := by
    have he : D * (1 - c ^ 2) = a + c * b := div_mul_cancel₀ _ hd.ne'
    linarith
  have bound (k : ℕ) : OscillationBound (fun w =>
      (update A p v r)^[k] (Real.log ∘ p) w - (update A q s r)^[k] (Real.log ∘ q) w) D := by
    induction k with
    | zero =>
      exact fun w z => (hp w z).trans ((le_add_of_nonneg_right
        (mul_nonneg hc (add_nonneg hb (mul_nonneg hc hD)))).trans_eq eq)
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact fun w z => (update_perturbation r hlo lower upper hp hv ih w z).trans_eq eq
  have rep (f : W → ℝ) (g : U → ℝ) (hf : ∀ w, 0 < f w) (hg : ∀ z, 0 < g z) :
      Function.Semiconj (scaledListener A) (update A f g r) (listenerStep 1 f g) :=
    fun x => (listenerStep_one A f g r pos hf hg x).symm
  rw [← (rep p v pp pv).iterate_right n _, ← (rep q s pq ps).iterate_right n _,
    odds_scaled pos, odds_scaled pos, add_sub_add_left_eq_sub]
  rw [show ∀ x y z t : ℝ, x - y - (z - t) = x - z - (y - t) by intros; ring]
  exact bound n i j

open Filter Topology

private theorem osc_dist {I : Type*} [Fintype I] (x y : I → ℝ) :
    OscillationBound (fun i => x i - y i) (2 * dist x y) := by
  intro i j
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (Real.dist_eq _ _ ▸ dist_le_pi_dist x y i) (Real.dist_eq _ _ ▸ dist_le_pi_dist x y j))

/-- Positive limiting weights suffice. The approximating weights may initially
omit some worlds or utterances. Along every diverging depth schedule the log
odds converge to those of the same fixed listener. -/
theorem listener_joint_limit (r : W) (hlo : 0 < lo)
    (lower : ∀ i j, lo ≤ A i j) (upper : ∀ i j, A i j ≤ hi)
    (pp : ∀ i, 0 < p i) (pv : ∀ j, 0 < v j) :
    ∃ L, Function.IsFixedPt (listenerStep 1 p v) L ∧
      ∀ (P : ℕ → W → ℝ) (V : ℕ → U → ℝ) (k : ℕ → ℕ),
        Tendsto P atTop (𝓝 p) → Tendsto V atTop (𝓝 v) → Tendsto k atTop atTop →
        ∀ i j u, Tendsto (fun n => logOdds
          ((listenerStep 1 (P n) (V n))^[k n] (scaledListener A (Real.log ∘ P n))) i j u)
            atTop (𝓝 (logOdds L i j u)) := by
  let : Nonempty W := ⟨r⟩
  have pos (i : W) (j : U) := hlo.trans_le (lower i j)
  obtain ⟨_, ⟨x, rfl⟩, fix, _, conv⟩ :=
    listener_one_existsUnique_converges A p v r pos pp pv
  refine ⟨_, fix, ?_⟩
  intro P V k hP hV hk i j u
  have hp := tendsto_pi_nhds.mp hP
  have hv := tendsto_pi_nhds.mp hV
  have ep : ∀ᶠ n in atTop, ∀ w, 0 < P n w :=
    eventually_all.mpr fun w => (hp w).eventually (lt_mem_nhds (pp w))
  have ev : ∀ᶠ n in atTop, ∀ z, 0 < V n z :=
    eventually_all.mpr fun z => (hv z).eventually (lt_mem_nhds (pv z))
  have lp : Tendsto (fun n => Real.log ∘ P n) atTop (𝓝 (Real.log ∘ p)) :=
    tendsto_pi_nhds.mpr fun w => (hp w).log (pp w).ne'
  have lv : Tendsto (fun n => Real.log ∘ V n) atTop (𝓝 (Real.log ∘ v)) :=
    tendsto_pi_nhds.mpr fun z => (hv z).log (pv z).ne'
  let c := 1 - lo / hi
  have err : Tendsto (fun n => (2 * dist (Real.log ∘ P n) (Real.log ∘ p) +
      c * (2 * dist (Real.log ∘ V n) (Real.log ∘ v))) / (1 - c ^ 2)) atTop (𝓝 0) := by
    simpa using (((lp.dist (tendsto_const_nhds (x := Real.log ∘ p))).const_mul (2 : ℝ)).add
      (((lv.dist (tendsto_const_nhds (x := Real.log ∘ v))).const_mul (2 : ℝ)).const_mul c)).div_const (1 - c ^ 2)
  have limit := (conv (Real.log ∘ p)).comp hk
  have entry (w : W) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp limit w) u
  have nz (w : W) : scaledListener A x w u ≠ 0 :=
    (div_pos (mul_pos (pos w u) (Real.exp_pos _))
      (Finset.sum_pos (fun z _ => mul_pos (pos z u) (Real.exp_pos _)) Finset.univ_nonempty)).ne'
  have exactLim := ((entry i).log (nz i)).sub ((entry j).log (nz j))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ep, ev, err.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp exactLim _ (half_pos hε)] with n pn vn en hn
  refine lt_of_le_of_lt (dist_triangle _ _ _) (lt_of_lt_of_eq (add_lt_add ?_ hn) (add_halves ε))
  rw [Real.dist_eq]
  exact (listener_uniform_error r hlo lower upper pn pp vn pv
    (osc_dist _ _) (osc_dist _ _) (k n) i j u).trans_lt en

end Hstar.Inference.RSA
