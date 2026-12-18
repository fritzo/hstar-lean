module

public import Hstar.Diffusion.Quadratic.EGraphCertificate
public import Hstar.Diffusion.Quadratic.MinSucc

/-!
# Incompleteness of the finite Horn table criterion
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

namespace MinSucc

def exampleGrammar := grammar (99/100) (by norm_num)

variable {E ι : Type} [Fintype E] (D : EGraph model E)

open Classical in
private theorem oneOutput (z : Option E) (a : ℝ) (ha : 0 ≤ a) :
    ∑ e : E, (if z = some e then a else 0) ≤ a := by
  cases z with
  | none => simpa
  | some i => simp

open Classical in
private theorem erased (n : ℕ) (f : E → Option E)
    (hf : ∀ i j, f i = some j → D.val i = 0) :
    ∑ i : E, ∑ e : E, (if f i = some e then D.iter exampleGrammar n i else 0) ≤ 1/100 := by
  have h := D.iter_expect_le exampleGrammar n (f := fun x => if x = 0 then 1 else 0)
    (by intro x; split <;> simp)
  cases n with
  | zero => simp [EGraph.iter]
  | succ n =>
    refine le_trans (b := ∑ i : E, D.iter exampleGrammar (n+1) i *
      (if D.val i = 0 then 1 else 0)) ?_ (h.trans ?_)
    · apply Finset.sum_le_sum
      intro i _
      cases he : f i with
      | none => simp; split <;> simp [D.iter_nonneg]
      | some j => simp [hf i j he]
    · rw [evolve, expect_step]
      norm_num [exampleGrammar, grammar, model, Law.point]

theorem inside_bound (n : ℕ) : ∑ i : E, D.iter exampleGrammar n i ≤ 1/10 := by
  classical
  induction n with
  | zero => simp [EGraph.iter]
  | succ n ih =>
    let v := D.iter exampleGrammar n
    have hv : ∀ i, 0 ≤ v i := D.iter_nonneg _ _
    have hl := erased D n (D.eraseL ()) (fun i j h => by
      have he := (D.eraseL_sound () i j h 0).symm.trans (D.eraseL_sound () i j h (D.val i))
      simpa [model] using he.symm)
    have hr := erased D n (D.eraseR ()) (fun i j h => by
      have he := (D.eraseR_sound () i j h 0).symm.trans (D.eraseR_sound () i j h (D.val i))
      simpa [model] using he.symm)
    let F := fun i j e => if D.eraseL () i = none ∧ D.eraseR () j = none ∧
        D.opE () i j = some e then v i * v j else 0
    have hb : ∑ e : E, ∑ i : E, ∑ j : E, F i j e ≤ 1/100 := by
      rw [Finset.sum_comm]
      have ha : (∑ i : E, v i)^2 ≤ 1/100 := by
        have hh : 0 ≤ ∑ i : E, v i := Finset.sum_nonneg fun i _ => hv i
        change ∑ i : E, v i ≤ 1/10 at ih
        nlinarith
      refine le_trans ?_ ha
      rw [sq, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      refine le_trans ?_ (oneOutput (D.opE () i j) _ (mul_nonneg (hv i) (hv j)))
      apply Finset.sum_le_sum
      intro e _
      unfold F
      split
      · next h => simp [h.2.2]
      · split <;> simp [mul_nonneg (hv i) (hv j)]
    rw [Finset.sum_comm] at hl hr
    change ∑ e : E, ((1-99/100) * (if D.genE () = some e then (1 : ℝ) else 0) +
      99/100 * ((∑ i : E, if D.eraseL () i = some e then v i else 0) +
      (∑ i : E, if D.eraseR () i = some e then v i else 0) + ∑ i : E, ∑ j : E, F i j e)) ≤ _
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold v at *
    linarith only [hl, hr, hb, oneOutput (D.genE ()) 1 zero_le_one]

/-- Every finite partition has a class whose rate exceeds its weight. -/
theorem obstruction [Fintype ι] [Nonempty ι] {cls : ℕ → ι} {N : ℕ}
    (T : HornTable exampleGrammar model D cls N) (w : ι → ℝ) (hw : ∀ j, 0 < w j) :
    ∃ j, w j < T.weightedRate (D.iter exampleGrammar N) w j := by
  classical
  obtain ⟨k, hk⟩ := (Set.finite_range D.val).bddAbove
  let f := fun t : ℕ => cls (k+1+t)
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image (Set.range f) w
    (Set.finite_univ.subset (Set.subset_univ _)) (Set.range_nonempty f)
  obtain ⟨t, rfl⟩ := hi
  let x := k+1+t
  have hne (e : E) : x ≠ D.val e := by
    have := hk (Set.mem_range_self e)
    unfold x
    omega
  have hdiag : model.op () x x = x+1 := by simp [model]
  have hw' : w (cls x) ≤ w (cls (model.op () x x)) := by
    rw [hdiag]
    exact hmin _ (Set.mem_range_self (t+1))
  have hl : w (cls x) ≤ T.maxWeightL w () (cls x) := by
    have hc := T.canL_sound () x x fun e _ _ => hne e
    exact hw'.trans (by
      unfold HornTable.maxWeightL
      simpa only [hc, ↓reduceIte] using Finset.le_sup'
        (fun i => if T.canL () (cls x) i then w i else 0)
        (Finset.mem_univ (cls (model.op () x x))))
  have hr : w (cls x) ≤ T.maxWeightR w () (cls x) := by
    have hc := T.canR_sound () x x fun e _ _ => hne e
    exact hw'.trans (by
      unfold HornTable.maxWeightR
      simpa only [hc, ↓reduceIte] using Finset.le_sup'
        (fun i => if T.canR () (cls x) i then w i else 0)
        (Finset.mem_univ (cls (model.op () x x))))
  have hs (s : Finset E) : 9/10 ≤ 1 - ∑ e ∈ s, D.iter exampleGrammar N e := by
    have h := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun e _ _ => D.iter_nonneg exampleGrammar N e)).trans (inside_bound D N)
    linarith
  refine ⟨cls x, ?_⟩
  change w (cls x) < 99/100 * (T.maxWeightL w () (cls x) *
    (1 - ∑ e ∈ T.certL () (cls x), D.iter exampleGrammar N e)) +
    99/100 * (T.maxWeightR w () (cls x) *
    (1 - ∑ e ∈ T.certR () (cls x), D.iter exampleGrammar N e))
  linarith only [hw (cls x), mul_le_mul hl (hs (T.certL () (cls x))) (by norm_num)
    ((hw _).le.trans hl), mul_le_mul hr (hs (T.certR () (cls x))) (by norm_num)
    ((hw _).le.trans hr)]

end MinSucc

end Hstar.Diffusion.Quadratic
