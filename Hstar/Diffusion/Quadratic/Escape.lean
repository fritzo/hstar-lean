module

public import Hstar.Diffusion.Quadratic.Limit
public import Hstar.Diffusion.Quadratic.Ground
import Hstar.Diffusion.Quadratic.Mass
import Hstar.Diffusion.Quadratic.Confinement

/-!
# Exact mass loss for infinite ground presentations
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

open Filter Topology

variable (G : Grammar A B) (M : Algebra A B X)

private theorem scalar_upper (hp : 1 < 2 * G.p) (f : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) (hk : ∃ k, f k < 1)
    (hs : ∀ n, f (n + 1) ≤ 1 - G.p + G.p * (f n) ^ 2) (b : ℝ) (hb : retention G < b) :
    ∀ᶠ n in atTop, f n < b := by
  have hd : ∀ t, retention G < t → t < 1 → 1 - G.p + G.p * t ^ 2 < t := by
    intro t ht ht1
    simp only [retention, hp.not_ge, ↓reduceIte] at ht
    have hv := (div_lt_iff₀ (by linarith : 0 < G.p)).mp ht
    linarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hv)]
  have step : ∀ n, f n < b → f (n + 1) < b := by
    intro n hn
    by_cases h : b < 1
    · exact (hs n).trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (h0 n) hn.le 2) G.valid.1)).trans_lt (hd b hb h))
    rcases lt_or_eq_of_le (le_of_not_gt h) with h' | rfl
    · exact (h1 _).trans_lt h'
    have hsq := pow_lt_pow_left₀ hn (h0 n) (by decide : (2 : ℕ) ≠ 0)
    linarith [hs n, mul_lt_mul_of_pos_left hsq (by linarith : 0 < G.p)]
  suffices ∃ m, f m < b by
    obtain ⟨m, hm⟩ := this
    filter_upwards [eventually_ge_atTop m] with n hn
    exact Nat.le_induction hm (fun k _ ih => step k ih) n hn
  by_contra! h
  have hm : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    rcases (h1 n).lt_or_eq with hn | hn
    · exact (hs n).trans (hd _ (hb.trans_le (h n)) hn).le
    · exact (h1 _).trans_eq hn.symm
  let t := ⨅ n, f n
  have ht : Tendsto f atTop (𝓝 t) :=
    tendsto_atTop_ciInf hm ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩
  obtain ⟨k, hk⟩ := hk
  have hlt : t < 1 := lt_of_le_of_lt (le_of_tendsto ht
    ((eventually_ge_atTop k).mono fun _ hn => hm hn)) hk
  have hbt : b ≤ t := ge_of_tendsto ht (Eventually.of_forall h)
  have he : t ≤ 1 - G.p + G.p * t ^ 2 := le_of_tendsto_of_tendsto
    ((tendsto_add_atTop_iff_nat 1).mpr ht)
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (ht.pow 2))) (Eventually.of_forall hs)
  exact (hd t (hb.trans_le hbt) hlt).not_ge he

variable {M}

theorem Exterior.atomLimit [Finite A] [Finite B] [Infinite X]
    (E : Exterior M) (h : Positive G) (hg : Generated M)
    {R : ℕ} (ho : ∀ x, x ∉ ball M R → E.outside x) :
    AtomLimit G M := by
  rcases le_or_gt (2 * G.p) 1 with hp | hp
  · exact atomLimit_of_le G M hp
  apply atomLimit_of_finite_upper
  intro s b hb
  let r := max R (s.sup (minSize M hg))
  have sub : (s : Set X) ⊆ ball M r := fun x hx =>
    (mem_ball_iff M hg x r).mpr ((Finset.le_sup (f := minSize M hg) hx).trans (le_max_right _ _))
  let f := fun n => (evolve G M n).prob (ball M r)
  have hk : ∃ k, f k < 1 := by
    obtain ⟨a, ha⟩ := (ball_finite M r).exists_notMem
    obtain ⟨k, hk⟩ := hg a
    obtain ⟨c, hc, hm⟩ := mass_eventually G h hk
    have hu : f k + (evolve G M k).mass a ≤ 1 := by
      unfold f Law.prob Law.mass
      rw [← Law.expect_add, ← (evolve G M k).expect_const 1]
      apply Law.mono
      intro x
      by_cases hx : x = a
      · simp [hx, ha]
      · simp only [hx, ↓reduceIte, add_zero]
        split <;> simp
    exact ⟨k, by linarith [hm k le_rfl]⟩
  have hs : ∀ n, f (n + 1) ≤ 1 - G.p + G.p * (f n) ^ 2 := by
    intro n
    unfold f
    rw [evolve]
    apply le_trans _ (step_upper G E _ (r := r) (fun x hx => ho x ?_))
    · apply Law.prob_mono
      rintro x ⟨k, hk, hbuild⟩
      exact ⟨k, by omega, hbuild⟩
    · rintro ⟨k, hk, hbuild⟩
      exact hx ⟨k, hk.trans (le_max_left _ _), hbuild⟩
  exact (scalar_upper G hp f (fun n => (Law.prob_bounds _ _).1)
    (fun n => (Law.prob_bounds _ _).2) hk hs b hb).mono fun n hn =>
      (Law.prob_mono _ sub).trans_lt hn

theorem Presentation.atomLimit [Finite A] [Finite B] [Infinite X]
    (P : Presentation M) (h : Positive G) : AtomLimit G M := by
  obtain ⟨E, he⟩ := P.hasExterior
  exact E.atomLimit G h P.generated he

theorem Presentation.escape [Finite A] [Finite B] [Infinite X]
    (P : Presentation M) (h : Positive G) (hp : 1 < 2 * G.p) :
    AtomLimit G M ∧ HasSum (lowerMass G M) ((1 - G.p) / G.p) :=
  ⟨P.atomLimit G h, by simpa [retention, hp.not_ge] using lowerMass_hasSum G M⟩

theorem free_generated : Generated (free A B) := by
  intro t
  induction t with
  | const a => exact ⟨1, .gen a⟩
  | node b _ _ ih jh =>
    obtain ⟨_, hl⟩ := ih
    obtain ⟨_, hr⟩ := jh
    exact ⟨_, .op b hl hr⟩

include G in
theorem free_infinite : Infinite (Expr A B) := by
  obtain ⟨a⟩ := G.generators.nonempty
  obtain ⟨b⟩ := G.operations.nonempty
  have h : ∀ n : ℕ, ∃ t : Expr A B, t.leaves = n + 1 := by
    intro n
    induction n with
    | zero => exact ⟨.const a, rfl⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨.node b t (.const a), by simp [Expr.leaves, ht]⟩
  choose f hf using h
  exact Infinite.of_injective f fun i j hij => by
    have := congrArg Expr.leaves hij
    rw [hf, hf] at this
    omega

theorem free_atomLimit [Finite A] [Finite B] (h : Positive G) : AtomLimit G (free A B) := by
  let := free_infinite G
  exact (freeExterior A B).atomLimit G h free_generated (R := 0) (fun _ _ => trivial)

end Hstar.Diffusion.Quadratic
