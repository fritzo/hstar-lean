module

public import Hstar.Diffusion.Quadratic.PredicateLimit
import Hstar.Diffusion.Quadratic.FiberCollapse
import Hstar.Diffusion.Quadratic.Mass

/-!
# Bounded entropy from predicates forcing a finite set of outputs
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

namespace PredicateTable

variable {A B X I : Type} {M : Algebra A B X} {G : Grammar A B}

private theorem bounded_info (hp : Positive G) (hg : Generated M) {s : Set X} (hs : s.Finite) :
    ∃ N : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ n ≥ N, ∀ x ∈ s, -Real.log ((evolve G M n).mass x) ≤ c := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, le_rfl, by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨N, c, hc, h⟩ := ih
    obtain ⟨k, hk⟩ := hg x
    obtain ⟨d, hd, hm⟩ := mass_eventually G hp hk
    refine ⟨max N k, max c (-Real.log d), hc.trans (le_max_left _ _), ?_⟩
    rintro n hn y (rfl | hy)
    · exact le_max_of_le_right (neg_le_neg (Real.log_le_log hd (hm n (le_of_max_le_right hn))))
    · exact le_max_of_le_left (h n (le_of_max_le_left hn) y hy)

variable {T : PredicateTable M I} {v : I → ℝ} {N : ℕ}

/-- Even when the other argument matters, it cannot pass unbounded information
through a finite set of possible results. No convergence conclusion is assumed. -/
theorem Floors.finite_outputs (h : T.Floors G N v) (hp : Positive G) (hg : Generated M)
    (l r : B → I) {s : Set X} (hs : s.Finite)
    (hit : ∀ b x y, x ∈ T.event (l b) ∨ y ∈ T.event (r b) → M.op b x y ∈ s)
    (hr : rate G l r v < 1) : BoundedEntropy G M := by
  classical
  obtain ⟨K, c, hc, hinfo⟩ := bounded_info hp hg hs
  let D := fun i : B → I => G.p * (1 - G.operations.expect (fun b => v (i b)))
  refine boundedEntropy_of_matrix G M (fun _ => ())
    (fun _ _ => D r + D l) (fun _ => productionEntropy G + G.p * c)
    (max N K) ?_ (fun _ => 1) (fun _ => zero_lt_one) (h.rate_nonneg l r) hr ?_
  · intro n hn i
    let u := evolve G M n
    let F : FiberStep G M u := {
      keepL := fun b _ y => y ∉ T.event (r b)
      keepR := fun b x _ => x ∉ T.event (l b)
      slack := c
      slack_nonneg := hc
      bound := by
        intro b x y hb hx hy
        by_cases hh : x ∈ T.event (l b) ∨ y ∈ T.event (r b)
        · have h0 (z : X) : 0 ≤ -Real.log (u.mass z) :=
            neg_nonneg.mpr (Real.log_nonpos (u.mass_nonneg z) (u.mass_le_one z))
          have h1 : 0 ≤ -Real.log G.p + -Real.log (G.operations.mass b) :=
            add_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.binary.le hp.nullary.le))
              (neg_nonneg.mpr (Real.log_nonpos hb.le (Law.mass_le_one _ _)))
          have h2 : -Real.log ((step G M u).mass (M.op b x y)) ≤ c :=
            hinfo (n+1) (by omega) _ (hit b x y hh)
          split_ifs <;> linarith [h0 x, h0 y]
        · have h1 := Real.log_le_log (mul_pos hp.binary (mul_pos hb (mul_pos hx hy)))
            (mass_op_le G M u b x y)
          rw [Real.log_mul hp.binary.ne' (mul_pos hb (mul_pos hx hy)).ne',
            Real.log_mul hb.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne'] at h1
          simp only [(not_or.mp hh).1, (not_or.mp hh).2, not_false_eq_true, ↓reduceIte]
          linarith
    }
    have hd (j : B → I) :
        G.p * G.operations.expect (fun b => u.prob {x | x ∉ T.event (j b)}) ≤ D j :=
      mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (survival h j n (by omega))) G.valid.1
    refine partEntropy_step_le G M (fun _ => ()) u hp.binary hp.nullary F
      (fun _ _ => D r) (fun _ _ => D l) ?_ ?_ i
    · rintro ⟨⟩ _ _ _
      refine le_trans ?_ (hd r)
      apply mul_le_mul_of_nonneg_left _ G.valid.1
      apply Law.mono; intro b; apply Law.mono; intro x
      by_cases hx : x ∈ T.event (r b) <;> simp [F, hx]
    · rintro ⟨⟩ _ _ _
      refine le_trans ?_ (hd l)
      apply mul_le_mul_of_nonneg_left _ G.valid.1
      apply Law.mono; intro b; apply Law.mono; intro x
      by_cases hx : x ∈ T.event (l b) <;> simp [F, hx]
  · intro j
    simp only [Finset.univ_unique, PUnit.default_eq_unit, one_mul, Finset.sum_const,
      Finset.card_singleton, smul_add, one_smul, mul_one]
    unfold D rate
    exact le_of_eq (by ring)

end PredicateTable

end Hstar.Diffusion.Quadratic
