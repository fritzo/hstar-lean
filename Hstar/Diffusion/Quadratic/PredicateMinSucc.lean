module

public import Hstar.Diffusion.Quadratic.MinSucc
public import Hstar.Diffusion.Quadratic.PredicateLimit
import Hstar.Diffusion.Quadratic.PredicateImage
import Hstar.Diffusion.Quadratic.Mass

/-!
# Finite principal cones suffice for successor of minimum
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

namespace MinSucc

open Filter Topology PredicateTable

/-- The predicates are the first K + 1 principal lower cones. -/
def cones (K : ℕ) : PredicateTable model (Fin (K + 1)) where
  event i := Set.Iic i.val
  gen _ _ := true
  rule i _ := if h : i.val = 0 then .miss else
    .either ⟨i.val-1, by omega⟩ ⟨i.val-1, by omega⟩
  gen_sound _ _ _ := Nat.zero_le _
  valid i _ := by split <;> trivial
  sound i _ x y := by
    split
    · exact False.elim
    · simp only [Gate.hits, Set.mem_Iic, model]
      omega

variable {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)

theorem cones_exact (K : ℕ) (i : Fin (K + 1)) :
    (cones K).iter (grammar p hp) 0 (i.val+1) i = 1 - tail p (i.val+1) := by
  classical
  let G := grammar p hp
  let T := cones K
  have hu (j : Fin (K + 1)) (n : ℕ) (hn : j.val+1 ≤ n) :
      T.iter G 0 n j ≤ 1 - tail p (j.val+1) := by
    have h := ((T.iter_sound G (T.zero G) n) j).2 n (by omega)
    refine h.trans ?_
    rw [← tail_exact hp _ n hn, le_sub_iff_add_le]
    change (evolve G model n).prob (Set.Iic j.val) +
      (evolve G model n).prob (Set.Ici (j.val+1)) ≤ 1
    unfold Law.prob
    rw [← Law.expect_add]
    refine le_trans (Law.mono _ ?_) (Law.expect_const _ 1).le
    intro x
    simp only [Set.mem_Iic, Set.mem_Ici]
    split_ifs <;> first | norm_num1; done | omega
  apply le_antisymm (hu i _ le_rfl)
  rcases i with ⟨j, hj⟩
  induction j with
  | zero =>
    rw [iter]
    apply le_max_of_le_right
    change 1 - tail p 1 ≤ (1-p) * 1 + p * 0
    simp [tail]
  | succ j ih =>
    let a : Fin (K + 1) := ⟨j, by omega⟩
    have he : T.iter G 0 (j+1) a = 1 - tail p (j+1) :=
      le_antisymm (hu a _ le_rfl) (ih a.isLt)
    rw [iter]
    apply le_max_of_le_right
    change 1 - tail p (j+2) ≤ (1-p) * 1 + p * (1 -
      (1 - T.iter G 0 (j+1) a) * (1 - T.iter G 0 (j+1) a))
    rw [he, tail]
    exact le_of_eq (by ring)

theorem cones_certify (h0 : 0 < p) (h1 : p < 1) :
    ∃ K : ℕ, let i := fun _ : Unit => Fin.last K
             rate (grammar p hp) i i ((cones K).iter (grammar p hp) 0 (K + 1)) < 1 ∧
             BoundedEntropy (grammar p hp) model := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp.1 h1
  obtain ⟨K, hk⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))).exists
  let i := fun _ : Unit => Fin.last K
  have hr : rate (grammar p hp) i i ((cones K).iter (grammar p hp) 0 (K + 1)) < 1 := by
    have he := cones_exact hp K (Fin.last K)
    simp only [Fin.val_last] at he
    change p * (2 - (cones K).iter (grammar p hp) 0 (K + 1) (Fin.last K) -
      (cones K).iter (grammar p hp) 0 (K + 1) (Fin.last K)) < 1
    rw [he]
    change p^K < 1/2 at hk
    have ha := (tail_bounds hp (K + 1)).2.1
    rw [pow_succ] at ha
    have hb : tail p (K + 1) < 1/2 :=
      lt_of_le_of_lt (ha.trans (mul_le_of_le_one_right (pow_nonneg hp.1 _) hp.2)) hk
    nlinarith [mul_lt_mul_of_pos_left hb h0]
  have hpos : Positive (grammar p hp) :=
    ⟨h0, h1, by rintro ⟨⟩; simp [grammar, Law.mass, Law.point],
      by rintro ⟨⟩; simp [grammar, Law.mass, Law.point]⟩
  refine ⟨K, hr, ?_⟩
  exact ((cones K).iter_sound _ ((cones K).zero (grammar p hp)) (K + 1)).finite_outputs
    hpos generated i i (Set.finite_Iic (K + 1)) (by
      intro b x y h
      simp only [cones, i, Fin.val_last, Set.mem_Iic, model] at h ⊢
      omega) hr

end MinSucc

end Hstar.Diffusion.Quadratic
