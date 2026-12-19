module

public import Hstar.Diffusion.Quadratic.Absorption
public import Hstar.Diffusion.Quadratic.PredicateLimit
import Hstar.Diffusion.Quadratic.Mass

/-!
# Bounded entropy from predicates forcing a finite set of outputs
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

namespace PredicateTable

variable {A B X I : Type} {M : Algebra A B X} {G : Grammar A B}

private theorem bounded_info (hp : Positive G) {s : Set X} (hs : s.Finite)
    (hreach : ∀ x ∈ s, ∃ k, Builds M x k) :
    ∃ N : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ n ≥ N, ∀ x ∈ s,
      0 < (evolve G M n).mass x ∧ -Real.log ((evolve G M n).mass x) ≤ c := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, le_rfl, by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨N, c, hc, h⟩ := ih (fun y hy => hreach y (Set.mem_insert_of_mem x hy))
    obtain ⟨k, hk⟩ := hreach x (Set.mem_insert x s)
    obtain ⟨d, hd, hm⟩ := mass_eventually G hp hk
    refine ⟨max N k, max c (-Real.log d), hc.trans (le_max_left _ _), ?_⟩
    rintro n hn y (rfl | hy)
    · have hmn := hm n (le_of_max_le_right hn)
      exact ⟨lt_of_lt_of_le hd hmn, le_max_of_le_right (neg_le_neg (Real.log_le_log hd hmn))⟩
    · have hy' := h n (le_of_max_le_left hn) y hy
      exact ⟨hy'.1, le_max_of_le_left hy'.2⟩

/-- Left finite-range collapse relative to a finite set `s`: either `M.op b x y ∈ s` for all `y`,
or every output `M.op b x y` is already attained at some probe `t ∈ s`. -/
def leftCollapse (M : Algebra A B X) (s : Set X) (b : B) : Set X :=
  {x | (∀ y, M.op b x y ∈ s) ∨ (∀ y, ∃ t ∈ s, M.op b x y = M.op b x t)}

/-- Right finite-range collapse relative to a finite set `s`: symmetric to `leftCollapse`. -/
def rightCollapse (M : Algebra A B X) (s : Set X) (b : B) : Set X :=
  {y | (∀ x, M.op b x y ∈ s) ∨ (∀ x, ∃ t ∈ s, M.op b x y = M.op b t y)}

theorem leftErasers_subset_leftCollapse {s : Set X} (hs : s.Nonempty) (b : B) :
    leftErasers M b ⊆ leftCollapse M s b := by
  intro x hx
  obtain ⟨t, ht⟩ := hs
  exact Or.inr fun y => ⟨t, ht, hx y t⟩

theorem rightErasers_subset_rightCollapse {s : Set X} (hs : s.Nonempty) (b : B) :
    rightErasers M b ⊆ rightCollapse M s b := by
  intro y hy
  obtain ⟨t, ht⟩ := hs
  exact Or.inr fun x => ⟨t, ht, hy x t⟩

variable {T : PredicateTable M I} {v : I → ℝ} {N : ℕ}

/-- Unified finite-range and erasure entropy bound: if `T.event (l b)` lies in `leftCollapse`,
`T.event (r b)` lies in `rightCollapse`, and simultaneous hits land in the finite reachable
set `s`, then `rate G l r v < 1` certifies `BoundedEntropy G M`. -/
theorem Floors.finite_collapse (h : T.Floors G N v) (hp : Positive G)
    (l r : B → I) {s : Set X} (hs : s.Finite) (hreach : ∀ x ∈ s, ∃ k, Builds M x k)
    (hl : ∀ b, T.event (l b) ⊆ leftCollapse M s b)
    (hr' : ∀ b, T.event (r b) ⊆ rightCollapse M s b)
    (hboth : ∀ b x y, x ∈ T.event (l b) → y ∈ T.event (r b) → M.op b x y ∈ s)
    (hr : rate G l r v < 1) : BoundedEntropy G M := by
  classical
  obtain ⟨K, c, hc, hinfo⟩ := bounded_info hp hs hreach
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
        have h0 (z : X) : 0 ≤ -Real.log (u.mass z) :=
          neg_nonneg.mpr (Real.log_nonpos (u.mass_nonneg z) (u.mass_le_one z))
        have h1 : 0 ≤ -Real.log G.p + -Real.log (G.operations.mass b) :=
          add_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.binary.le hp.nullary.le))
            (neg_nonneg.mpr (Real.log_nonpos hb.le (Law.mass_le_one _ _)))
        by_cases hxl : x ∈ T.event (l b)
        · by_cases hyr : y ∈ T.event (r b)
          · have h2 : -Real.log ((step G M u).mass (M.op b x y)) ≤ c :=
              (hinfo (n + 1) (by omega) _ (hboth b x y hxl hyr)).2
            simp only [hxl, hyr, not_true_eq_false, ↓reduceIte]
            linarith
          · simp only [hxl, hyr, not_true_eq_false, not_false_eq_true, ↓reduceIte]
            rcases hl b hxl with hout | hprobe
            · have h2 : -Real.log ((step G M u).mass (M.op b x y)) ≤ c :=
                (hinfo (n + 1) (by omega) _ (hout y)).2
              linarith [h0 x]
            · obtain ⟨t, ht, heq⟩ := hprobe y
              obtain ⟨htpos, htinfo⟩ := hinfo n (by omega) t ht
              have hmass : G.p * G.operations.mass b * u.mass x * u.mass t ≤
                  (step G M u).mass (M.op b x y) := by
                rw [heq]
                simpa [mul_assoc] using mass_op_le G M u b x t
              have hlog := Real.log_le_log
                (mul_pos (mul_pos (mul_pos hp.binary hb) hx) htpos) hmass
              rw [Real.log_mul (mul_pos (mul_pos hp.binary hb) hx).ne' htpos.ne',
                Real.log_mul (mul_pos hp.binary hb).ne' hx.ne',
                Real.log_mul hp.binary.ne' hb.ne'] at hlog
              linarith
        · by_cases hyr : y ∈ T.event (r b)
          · simp only [hxl, hyr, not_true_eq_false, not_false_eq_true, ↓reduceIte]
            rcases hr' b hyr with hout | hprobe
            · have h2 : -Real.log ((step G M u).mass (M.op b x y)) ≤ c :=
                (hinfo (n + 1) (by omega) _ (hout x)).2
              linarith [h0 y]
            · obtain ⟨t, ht, heq⟩ := hprobe x
              obtain ⟨htpos, htinfo⟩ := hinfo n (by omega) t ht
              have hmass : G.p * G.operations.mass b * u.mass t * u.mass y ≤
                  (step G M u).mass (M.op b x y) := by
                rw [heq]
                simpa [mul_assoc] using mass_op_le G M u b t y
              have hlog := Real.log_le_log
                (mul_pos (mul_pos (mul_pos hp.binary hb) htpos) hy) hmass
              rw [Real.log_mul (mul_pos (mul_pos hp.binary hb) htpos).ne' hy.ne',
                Real.log_mul (mul_pos hp.binary hb).ne' htpos.ne',
                Real.log_mul hp.binary.ne' hb.ne'] at hlog
              linarith
          · have hlog := Real.log_le_log (mul_pos hp.binary (mul_pos hb (mul_pos hx hy)))
              (mass_op_le G M u b x y)
            rw [Real.log_mul hp.binary.ne' (mul_pos hb (mul_pos hx hy)).ne',
              Real.log_mul hb.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne'] at hlog
            simp only [hxl, hyr, not_false_eq_true, ↓reduceIte]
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

/-- Even when the other argument matters, it cannot pass unbounded information
through a finite set of possible results. No convergence conclusion is assumed. -/
theorem Floors.finite_outputs (h : T.Floors G N v) (hp : Positive G) (hg : Generated M)
    (l r : B → I) {s : Set X} (hs : s.Finite)
    (hit : ∀ b x y, x ∈ T.event (l b) ∨ y ∈ T.event (r b) → M.op b x y ∈ s)
    (hr : rate G l r v < 1) : BoundedEntropy G M :=
  h.finite_collapse hp l r hs (fun x _ => hg x)
    (fun b x hx => Or.inl fun y => hit b x y (Or.inl hx))
    (fun b y hy => Or.inl fun x => hit b x y (Or.inr hy))
    (fun b x y hx _ => hit b x y (Or.inl hx)) hr

end PredicateTable

end Hstar.Diffusion.Quadratic
