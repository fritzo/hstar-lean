module

public import Hstar.Diffusion.Quadratic.Upper
public import Hstar.Diffusion.Quadratic.Exterior
public import Hstar.Diffusion.Quadratic.Growth
import Hstar.Diffusion.Quadratic.Mass

/-!
# Entropy divergence from one reachable exterior element
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

variable (G : Grammar A B) {M : Algebra A B X}

/-- Every function has strictly positive weight, including its arity choice. -/
structure Positive : Prop where
  binary : 0 < G.p
  nullary : G.p < 1
  gen : ∀ a, 0 < G.generators.mass a
  op : ∀ b, 0 < G.operations.mass b

theorem mass_eventually (h : Positive G) {x : X} {k : ℕ} (hx : Builds M x k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ k, c ≤ (evolve G M n).mass x := by
  induction hx with
  | gen a =>
    refine ⟨_, mul_pos (sub_pos.mpr h.nullary) (h.gen a), ?_⟩
    rintro (_ | n) hn
    · omega
    exact mass_gen_le G M _ a
  | @op b x y i j hx hy ih jh =>
    obtain ⟨c, hc, ic⟩ := ih
    obtain ⟨d, hd, jd⟩ := jh
    refine ⟨_, mul_pos h.binary (mul_pos (h.op b) (mul_pos hc hd)), ?_⟩
    have hi := hx.pos M
    have hj := hy.pos M
    rintro (_ | n) hn
    · omega
    refine le_trans ?_ (mass_op_le G M (evolve G M n) b x y)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul (ic n (by omega)) (jd n (by omega)) hd.le (Law.mass_nonneg _ _))
      (h.op b).le) h.binary.le

theorem Exterior.linear_lower (E : Exterior M) (h : Positive G) (hp : 1 ≤ 2 * G.p)
    {a : X} {k : ℕ} (ha : E.outside a) (hk : Builds M a k) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, n * d ≤ entropy (evolve G M (k + n)) := by
  obtain ⟨c, hc, hmass⟩ := mass_eventually G h hk
  have hl := neg_pos.mpr (Real.log_neg h.binary h.nullary)
  let d := G.p * (c * -Real.log G.p)
  refine ⟨d, mul_pos h.binary (mul_pos hc hl), fun n => ?_⟩
  apply le_trans _ (E.contribution_le _)
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Nat.add_zero]
    rw [← (evolve G M k).expect_const 0]
    exact Law.mono _ (E.score_nonneg _)
  | succ n ih =>
    rw [← Nat.add_assoc, evolve, Nat.cast_succ]
    apply le_trans _ (E.contribution_step G _ h.binary a ha)
    have hi := mul_le_mul_of_nonneg_right hp
      ((mul_nonneg (Nat.cast_nonneg n) (mul_pos h.binary (mul_pos hc hl)).le).trans ih)
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hmass (k + n) (by omega)) hl.le) h.binary.le
    unfold d at *
    linarith

theorem Exterior.boundedEntropy_iff (E : Exterior M) (h : Positive G)
    {a : X} {k : ℕ} (ha : E.outside a) (hk : Builds M a k) :
    BoundedEntropy G M ↔ 2 * G.p < 1 := by
  refine ⟨?_, boundedEntropy_of_lt G M h.binary⟩
  rintro ⟨C, hC⟩
  by_contra! hp
  obtain ⟨d, hd, hlow⟩ := E.linear_lower G h hp ha hk
  obtain ⟨n, hn⟩ := exists_nat_gt (C / d)
  exact (not_lt_of_ge ((hlow n).trans (hC _))) ((div_lt_iff₀ hd).mp hn)

end Hstar.Diffusion.Quadratic
