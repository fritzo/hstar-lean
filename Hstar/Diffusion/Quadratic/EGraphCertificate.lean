module

public import Hstar.Diffusion.Quadratic.Growth
public import Hstar.Diffusion.Quadratic.Upper
import Hstar.Diffusion.Quadratic.Absorption
import Hstar.Diffusion.Quadratic.Mass

/-!
# Certified subcriticality from finite E-graph inside iteration and Horn absorption

Formalizes the end-to-end procedure for certifying subcriticality (`BoundedEntropy G M`)
of a PCFG `G` on an arbitrary algebra `M` using:
1. A finite sound E-graph `EG : EGraph M E` (without assuming completeness / injectivity
   of `EG.val : E → X`).
2. Forward inside iteration `EG.iter G N : E → ℝ` starting from `0` (with optional
   certified left- or right-erasing edges), proved monotone and sound:
   `∑ e : E, EG.iter G n e * f (EG.val e) ≤ (evolve G M n).expect f`.
3. A finite Horn/class absorption table `HornTable` over a small partition `cls : X → ι`
   whose non-double-counting weighted rate `T.weightedRate v w j` is computed by linear
   sums over E-nodes and max-weight transitions over `ι`.
4. `HornTable.boundedEntropy`: if there exist `w > 0` and `r < 1` with
   `T.weightedRate (EG.iter G N) w j ≤ r * w j` for all `j`, then
   `BoundedEntropy G M` holds on `M`.
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X E ι : Type}

/-- A finite sound E-graph embedded in an algebra `M`.
Injectivity of `val` is not assumed: distinct E-nodes may denote the same element of `M`. -/
structure EGraph (M : Algebra A B X) (E : Type) where
  val : E → X
  genE : A → Option E
  opE : B → E → E → Option E
  eraseL : B → E → Option E
  eraseR : B → E → Option E
  genE_sound : ∀ a e, genE a = some e → val e = M.gen a
  opE_sound : ∀ b e1 e2 e, opE b e1 e2 = some e → val e = M.op b (val e1) (val e2)
  eraseL_sound : ∀ b e1 e, eraseL b e1 = some e → ∀ y, val e = M.op b (val e1) y
  eraseR_sound : ∀ b e2 e, eraseR b e2 = some e → ∀ x, val e = M.op b x (val e2)
  erase_disjoint : ∀ b, (∀ e1, eraseL b e1 = none) ∨ (∀ e2, eraseR b e2 = none)

namespace EGraph

variable {M : Algebra A B X} (EG : EGraph M E) (G : Grammar A B)

open Classical in
/-- One step of forward inside iteration on the finite E-graph. -/
def step [Fintype E] (v : E → ℝ) (e : E) : ℝ :=
  (1 - G.p) * G.generators.expect (fun a => if EG.genE a = some e then 1 else 0) +
  G.p * G.operations.expect (fun b =>
    (∑ e1 : E, if EG.eraseL b e1 = some e then v e1 else 0) +
    (∑ e2 : E, if EG.eraseR b e2 = some e then v e2 else 0) +
    (∑ e1 : E, ∑ e2 : E,
      if EG.eraseL b e1 = none ∧ EG.eraseR b e2 = none ∧ EG.opE b e1 e2 = some e
      then v e1 * v e2 else 0))

/-- `n` steps of forward inside iteration on the E-graph starting from `0`. -/
def iter [Fintype E] : ℕ → E → ℝ
  | 0, _ => 0
  | n + 1, e => EG.step G (iter n) e

theorem step_nonneg [Fintype E] {v : E → ℝ} (hv : ∀ e, 0 ≤ v e) (e : E) :
    0 ≤ EG.step G v e := by
  classical
  unfold step
  refine add_nonneg (mul_nonneg (sub_nonneg.mpr G.valid.2) ?_) (mul_nonneg G.valid.1 ?_)
  · calc (0 : ℝ) = G.generators.expect (fun _ => 0) := (G.generators.expect_const 0).symm
      _ ≤ _ := Law.mono _ fun a => by split <;> simp
  · calc (0 : ℝ) = G.operations.expect (fun _ => 0) := (G.operations.expect_const 0).symm
      _ ≤ _ := Law.mono _ fun b => add_nonneg
        (add_nonneg
          (Finset.sum_nonneg fun e1 _ => by
            split
            · exact hv e1
            · exact le_rfl)
          (Finset.sum_nonneg fun e2 _ => by
            split
            · exact hv e2
            · exact le_rfl))
        (Finset.sum_nonneg fun e1 _ => Finset.sum_nonneg fun e2 _ => by
          split
          · exact mul_nonneg (hv e1) (hv e2)
          · exact le_rfl)

theorem step_mono [Fintype E] {v w : E → ℝ} (hv : ∀ e, 0 ≤ v e) (hvw : ∀ e, v e ≤ w e) (e : E) :
    EG.step G v e ≤ EG.step G w e := by
  classical
  unfold step
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Law.mono _ fun b => add_le_add
    (add_le_add
      (Finset.sum_le_sum fun e1 _ => by
        split
        · exact hvw e1
        · exact le_rfl)
      (Finset.sum_le_sum fun e2 _ => by
        split
        · exact hvw e2
        · exact le_rfl))
    (Finset.sum_le_sum fun e1 _ => Finset.sum_le_sum fun e2 _ => by
      split
      · exact mul_le_mul (hvw e1) (hvw e2) (hv e2) ((hv e1).trans (hvw e1))
      · exact le_rfl)) G.valid.1)

theorem iter_nonneg [Fintype E] (n : ℕ) (e : E) : 0 ≤ EG.iter G n e := by
  induction n generalizing e with
  | zero => exact le_rfl
  | succ n ih => exact EG.step_nonneg G ih e

theorem iter_mono [Fintype E] (e : E) : Monotone (fun n => EG.iter G n e) := by
  have hsucc : ∀ n e, EG.iter G n e ≤ EG.iter G (n + 1) e := by
    intro n
    induction n with
    | zero => intro e; exact EG.iter_nonneg G 1 e
    | succ n ih => intro e; exact EG.step_mono G (EG.iter_nonneg G n) ih e
  intro i j hij
  exact Nat.le_induction le_rfl (fun k _ ih => ih.trans (hsucc k e)) j hij

/-- Soundness of E-graph forward inside iteration: for every nonnegative observable `f`
on `M`, the E-graph sum `∑ e, v_n(e) * f(val e)` is bounded above by `(evolve n).expect f`.
No injectivity of `val` is required. -/
theorem iter_expect_le [Fintype E] (n : ℕ) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ e : E, EG.iter G n e * f (EG.val e) ≤ (evolve G M n).expect f := by
  classical
  induction n generalizing f with
  | zero =>
    simp only [iter, zero_mul, Finset.sum_const_zero]
    rw [← (evolve G M 0).expect_const 0]
    exact Law.mono _ hf
  | succ n ih =>
    let v := EG.iter G n
    have hv : ∀ e, 0 ≤ v e := EG.iter_nonneg G n
    rw [evolve, expect_step]
    have hsplit : (∑ e : E, EG.step G v e * f (EG.val e)) =
        (1 - G.p) * G.generators.expect (fun a =>
          ∑ e : E, (if EG.genE a = some e then (1 : ℝ) else 0) * f (EG.val e)) +
        G.p * G.operations.expect (fun b =>
          (∑ e1 : E, ∑ e : E, (if EG.eraseL b e1 = some e then v e1 else 0) * f (EG.val e)) +
          (∑ e2 : E, ∑ e : E, (if EG.eraseR b e2 = some e then v e2 else 0) * f (EG.val e)) +
          (∑ e1 : E, ∑ e2 : E, ∑ e : E,
            (if EG.eraseL b e1 = none ∧ EG.eraseR b e2 = none ∧ EG.opE b e1 e2 = some e
             then v e1 * v e2 else 0) * f (EG.val e))) := by
      unfold step
      obtain ⟨sa, hsa⟩ := G.generators.finite_sum
      obtain ⟨sb, hsb⟩ := G.operations.finite_sum
      simp_rw [hsa sa (Finset.Subset.refl sa), hsb sb (Finset.Subset.refl sb)]
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun e _ => by ring
      · congr 1
        · congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e2 _ => Finset.sum_congr rfl fun e _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e2 _ => Finset.sum_congr rfl fun e _ => by ring
    change ∑ e : E, EG.step G v e * f (EG.val e) ≤ _
    rw [hsplit]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr G.valid.2)
      apply Law.mono; intro a
      cases hga : EG.genE a with
      | none => simp [hf]
      | some e0 =>
        rw [Finset.sum_eq_single e0]
        · simp [EG.genE_sound a e0 hga]
        · intro e _ hne; simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · apply mul_le_mul_of_nonneg_left _ G.valid.1
      apply Law.mono; intro b
      rcases EG.erase_disjoint b with hnoL | hnoR
      · -- Right-erasing branch: `eraseL b _ = none`.
        have hL0 : (∑ e1 : E, ∑ e : E,
            (if EG.eraseL b e1 = some e then v e1 else 0) * f (EG.val e)) = 0 := by
          simp [hnoL]
        rw [hL0, zero_add]
        have hinner :
            (∑ e2 : E, ∑ e : E, (if EG.eraseR b e2 = some e then v e2 else 0) * f (EG.val e)) +
            (∑ e1 : E, ∑ e2 : E, ∑ e : E,
              (if EG.eraseL b e1 = none ∧ EG.eraseR b e2 = none ∧ EG.opE b e1 e2 = some e
               then v e1 * v e2 else 0) * f (EG.val e)) ≤
            ∑ e2 : E, v e2 * (evolve G M n).expect (fun x => f (M.op b x (EG.val e2))) := by
          conv_lhs => rhs; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun e2 _ => ?_
          cases her : EG.eraseR b e2 with
          | some e0 =>
            have h2 : (∑ e1 : E, ∑ e : E,
                (if EG.eraseL b e1 = none ∧ (some e0 : Option E) = none ∧ EG.opE b e1 e2 = some e
                 then v e1 * v e2 else 0) * f (EG.val e)) = 0 := by simp
            rw [h2, add_zero, Finset.sum_eq_single e0]
            · simp only [↓reduceIte]
              have hconst : (evolve G M n).expect (fun x => f (M.op b x (EG.val e2))) =
                  f (EG.val e0) := by
                have hfun : (fun x => f (M.op b x (EG.val e2))) = fun _ => f (EG.val e0) :=
                  funext fun x => congrArg f (EG.eraseR_sound b e2 e0 her x).symm
                rw [hfun, Law.expect_const]
              rw [hconst]
            · intro e _ hne; simp [Ne.symm hne]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          | none =>
            have h1 : (∑ e : E, (if (none : Option E) = some e then v e2 else 0) * f (EG.val e)) = 0 := by
              simp
            rw [h1, zero_add]
            have h2 : (∑ e1 : E, ∑ e : E,
                (if EG.eraseL b e1 = none ∧ (none : Option E) = none ∧ EG.opE b e1 e2 = some e
                 then v e1 * v e2 else 0) * f (EG.val e)) ≤
                v e2 * ∑ e1 : E, v e1 * f (M.op b (EG.val e1) (EG.val e2)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun e1 _ => ?_
              cases hop : EG.opE b e1 e2 with
              | none =>
                simp only [hnoL, true_and, reduceCtorEq, ↓reduceIte, zero_mul, Finset.sum_const_zero]
                exact mul_nonneg (hv e2) (mul_nonneg (hv e1) (hf _))
              | some e0 =>
                rw [Finset.sum_eq_single e0]
                · simp only [hnoL, true_and, ↓reduceIte, EG.opE_sound b e1 e2 e0 hop]
                  ring_nf; exact le_rfl
                · intro e _ hne; simp [Ne.symm hne]
                · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            exact h2.trans (mul_le_mul_of_nonneg_left
              (ih (f := fun x => f (M.op b x (EG.val e2))) fun x => hf _) (hv e2))
        have hswap : (evolve G M n).expect (fun y => (evolve G M n).expect fun x => f (M.op b x y)) =
            (evolve G M n).expect (fun x => (evolve G M n).expect fun y => f (M.op b x y)) := by
          obtain ⟨s, hs⟩ := (evolve G M n).finite_sum
          simp_rw [hs s (Finset.Subset.refl s), Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [← hswap]
        refine hinner.trans ?_
        exact ih (f := fun y => (evolve G M n).expect fun x => f (M.op b x y)) fun y => by
          rw [← (evolve G M n).expect_const 0]
          exact Law.mono _ fun x => hf _
      · -- Left-erasing branch: `eraseR b _ = none`.
        have hR0 : (∑ e2 : E, ∑ e : E,
            (if EG.eraseR b e2 = some e then v e2 else 0) * f (EG.val e)) = 0 := by
          simp [hnoR]
        rw [hR0, add_zero]
        have hinner :
            (∑ e1 : E, ∑ e : E, (if EG.eraseL b e1 = some e then v e1 else 0) * f (EG.val e)) +
            (∑ e1 : E, ∑ e2 : E, ∑ e : E,
              (if EG.eraseL b e1 = none ∧ EG.eraseR b e2 = none ∧ EG.opE b e1 e2 = some e
               then v e1 * v e2 else 0) * f (EG.val e)) ≤
            ∑ e1 : E, v e1 * (evolve G M n).expect (fun y => f (M.op b (EG.val e1) y)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun e1 _ => ?_
          cases hel : EG.eraseL b e1 with
          | some e0 =>
            have h2 : (∑ e2 : E, ∑ e : E,
                (if (some e0 : Option E) = none ∧ EG.eraseR b e2 = none ∧ EG.opE b e1 e2 = some e
                 then v e1 * v e2 else 0) * f (EG.val e)) = 0 := by simp
            rw [h2, add_zero, Finset.sum_eq_single e0]
            · simp only [↓reduceIte]
              have hconst : (evolve G M n).expect (fun y => f (M.op b (EG.val e1) y)) =
                  f (EG.val e0) := by
                have hfun : (fun y => f (M.op b (EG.val e1) y)) = fun _ => f (EG.val e0) :=
                  funext fun y => congrArg f (EG.eraseL_sound b e1 e0 hel y).symm
                rw [hfun, Law.expect_const]
              rw [hconst]
            · intro e _ hne; simp [Ne.symm hne]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          | none =>
            have h1 : (∑ e : E, (if (none : Option E) = some e then v e1 else 0) * f (EG.val e)) = 0 := by
              simp
            rw [h1, zero_add]
            have h2 : (∑ e2 : E, ∑ e : E,
                (if (none : Option E) = none ∧ EG.eraseR b e2 = none ∧ EG.opE b e1 e2 = some e
                 then v e1 * v e2 else 0) * f (EG.val e)) ≤
                v e1 * ∑ e2 : E, v e2 * f (M.op b (EG.val e1) (EG.val e2)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun e2 _ => ?_
              cases hop : EG.opE b e1 e2 with
              | none =>
                simp only [hnoR, true_and, reduceCtorEq, ↓reduceIte, zero_mul, Finset.sum_const_zero]
                exact mul_nonneg (hv e1) (mul_nonneg (hv e2) (hf _))
              | some e0 =>
                rw [Finset.sum_eq_single e0]
                · simp [hnoR, EG.opE_sound b e1 e2 e0 hop, mul_assoc]
                · intro e _ hne; simp [Ne.symm hne]
                · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            exact h2.trans (mul_le_mul_of_nonneg_left
              (ih (f := fun y => f (M.op b (EG.val e1) y)) fun y => hf _) (hv e1))
        refine hinner.trans ?_
        exact ih (f := fun x => (evolve G M n).expect fun y => f (M.op b x y)) fun x => by
          rw [← (evolve G M n).expect_const 0]
          exact Law.mono _ fun y => hf _

theorem iter_mass_le [Fintype E] (n : ℕ) (e : E) :
    EG.iter G n e ≤ (evolve G M n).mass (EG.val e) := by
  classical
  have h := EG.iter_expect_le G n (f := fun x => if x = EG.val e then (1 : ℝ) else 0)
    (fun x => by split <;> simp)
  have h1 : EG.iter G n e ≤ ∑ e' : E, EG.iter G n e' * (if EG.val e' = EG.val e then 1 else 0) := by
    have hmem := Finset.single_le_sum
      (f := fun e' : E => EG.iter G n e' * (if EG.val e' = EG.val e then (1 : ℝ) else 0))
      (fun e' _ => mul_nonneg (EG.iter_nonneg G n e') (by split <;> simp)) (Finset.mem_univ e)
    simpa using hmem
  exact h1.trans h

theorem iter_subset_le_prob [Fintype E] (s : Finset E) {N n : ℕ} (hn : N ≤ n) :
    ∑ e ∈ s, EG.iter G N e ≤
      (evolve G M n).prob {x | ∃ e ∈ s, 0 < EG.iter G N e ∧ x = EG.val e} := by
  classical
  let Q : Set X := {x | ∃ e ∈ s, 0 < EG.iter G N e ∧ x = EG.val e}
  have h1 : (∑ e ∈ s, EG.iter G N e) ≤ ∑ e : E, EG.iter G n e * (if EG.val e ∈ Q then 1 else 0) := by
    have hsub : (∑ e ∈ s, EG.iter G N e) ≤
        ∑ e ∈ s, EG.iter G n e * (if EG.val e ∈ Q then 1 else 0) := by
      refine Finset.sum_le_sum fun e he => ?_
      rcases (EG.iter_nonneg G N e).eq_or_lt with hz | hpos
      · rw [← hz]
        exact mul_nonneg (EG.iter_nonneg G n e) (by split <;> simp)
      · have hmem : EG.val e ∈ Q := ⟨e, he, hpos, rfl⟩
        simpa [hmem] using EG.iter_mono G e hn
    exact hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun e _ _ =>
      mul_nonneg (EG.iter_nonneg G n e) (by split <;> simp))
  have h2 := EG.iter_expect_le G n (f := fun x => if x ∈ Q then (1 : ℝ) else 0)
    fun x => by split <;> simp
  exact h1.trans (h2.trans_eq (by
    unfold Law.prob
    congr 1; funext x
    by_cases hx : x ∈ Q <;> simp [Q, hx]))

/-- Self-contained Horn-floor helper: if a fiber set `S : Set X` contains `EG.val e`
for an E-node `e`, then `EG.iter G N e` is a uniform lower bound on `(evolve G M n).prob S`
for all `n ≥ N`. -/
theorem prob_ge_of_mem_iter [Fintype E] {S : Set X} (e : E) (he : EG.val e ∈ S)
    {N n : ℕ} (hn : N ≤ n) :
    EG.iter G N e ≤ (evolve G M n).prob S := by
  have h1 : EG.iter G N e ≤ (evolve G M n).mass (EG.val e) :=
    (EG.iter_mono G e hn).trans (EG.iter_mass_le G n e)
  have h2 : (evolve G M n).mass (EG.val e) ≤ (evolve G M n).prob S := by
    unfold Law.mass Law.prob
    apply Law.mono; intro x
    by_cases hx : x = EG.val e
    · simp [hx, he]
    · simp only [hx, ↓reduceIte]
      split <;> simp
  exact h1.trans h2

end EGraph

/-- A finite Horn/class absorption table over an E-graph `EG` and class partition `cls : X → ι`.
For each binary operation `b` and class `j`:
- `certR b j` lists E-nodes `e` whose left application `M.op b (val e)` absorbs every `y`
  of class `j` inside a constant fiber `absorbR b e` of mass at least `floor > 0`.
- `certL b j` lists E-nodes `e` whose right application `M.op b · (val e)` absorbs every `x`
  of class `j` inside a constant fiber `absorbL b e` of mass at least `floor > 0`.
- `canL b j i` / `canR b j i` bound which target classes `i` can be reached when the
  left / right argument has class `j` and is not absorbed. -/
structure HornTable [Fintype E] (G : Grammar A B) (M : Algebra A B X) (EG : EGraph M E)
    (cls : X → ι) (N : ℕ) where
  certR : B → ι → Finset E
  certL : B → ι → Finset E
  absorbR : B → E → Set X
  absorbL : B → E → Set X
  canL : B → ι → ι → Prop
  canR : B → ι → ι → Prop
  floor : ℝ
  floor_pos : 0 < floor
  floor_le_one : floor ≤ 1
  memR : ∀ b j, ∀ e ∈ certR b j, ∀ y, cls y = j → y ∈ absorbR b e
  eqR : ∀ b j, ∀ e ∈ certR b j, ∀ y ∈ absorbR b e, ∀ y' ∈ absorbR b e,
    M.op b (EG.val e) y' = M.op b (EG.val e) y
  probR_ge : ∀ b j, ∀ e ∈ certR b j, ∀ n ≥ N, floor ≤ (evolve G M n).prob (absorbR b e)
  memL : ∀ b j, ∀ e ∈ certL b j, ∀ x, cls x = j → x ∈ absorbL b e
  eqL : ∀ b j, ∀ e ∈ certL b j, ∀ x ∈ absorbL b e, ∀ x' ∈ absorbL b e,
    M.op b x' (EG.val e) = M.op b x (EG.val e)
  probL_ge : ∀ b j, ∀ e ∈ certL b j, ∀ n ≥ N, floor ≤ (evolve G M n).prob (absorbL b e)
  canL_sound : ∀ b x y, (∀ e ∈ certL b (cls x), 0 < EG.iter G N e → y ≠ EG.val e) →
    canL b (cls x) (cls (M.op b x y))
  canR_sound : ∀ b x y, (∀ e ∈ certR b (cls y), 0 < EG.iter G N e → x ≠ EG.val e) →
    canR b (cls y) (cls (M.op b x y))

namespace HornTable

variable [Fintype E] {G : Grammar A B} {M : Algebra A B X} {EG : EGraph M E}
  {cls : X → ι} {N : ℕ}

open Classical in
/-- Maximum target-class weight `max_{i : canL b j i} w i` (or `0` if none). -/
def maxWeightL [Fintype ι] [Nonempty ι] (T : HornTable G M EG cls N)
    (w : ι → ℝ) (b : B) (j : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => if T.canL b j i then w i else 0

open Classical in
/-- Maximum target-class weight `max_{i : canR b j i} w i` (or `0` if none). -/
def maxWeightR [Fintype ι] [Nonempty ι] (T : HornTable G M EG cls N)
    (w : ι → ℝ) (b : B) (j : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => if T.canR b j i then w i else 0

/-- Left-argument weighted survival rate for class `j` without multi-class double-counting. -/
def weightedRateL [Fintype ι] [Nonempty ι] (T : HornTable G M EG cls N)
    (v : E → ℝ) (w : ι → ℝ) (j : ι) : ℝ :=
  G.p * G.operations.expect fun b =>
    T.maxWeightL w b j * (1 - ∑ e ∈ T.certL b j, v e)

/-- Right-argument weighted survival rate for class `j` without multi-class double-counting. -/
def weightedRateR [Fintype ι] [Nonempty ι] (T : HornTable G M EG cls N)
    (v : E → ℝ) (w : ι → ℝ) (j : ι) : ℝ :=
  G.p * G.operations.expect fun b =>
    T.maxWeightR w b j * (1 - ∑ e ∈ T.certR b j, v e)

/-- Total non-double-counting weighted survival rate for class `j`:
`p * E_b [ max_{canL b j i} w_i * (1 - ∑_{certL b j} v) +
           max_{canR b j i} w_i * (1 - ∑_{certR b j} v) ]`. -/
def weightedRate [Fintype ι] [Nonempty ι] (T : HornTable G M EG cls N)
    (v : E → ℝ) (w : ι → ℝ) (j : ι) : ℝ :=
  T.weightedRateL v w j + T.weightedRateR v w j

def keepL (T : HornTable G M EG cls N) (b : B) (x y : X) : Prop :=
  ¬ ∃ e ∈ T.certL b (cls x), 0 < EG.iter G N e ∧ y = EG.val e

def keepR (T : HornTable G M EG cls N) (b : B) (x y : X) : Prop :=
  ¬ ∃ e ∈ T.certR b (cls y), 0 < EG.iter G N e ∧ x = EG.val e

open Classical in
/-- Expected weight charged to each surviving input, independent of the score used. -/
theorem survival [Fintype ι] [Nonempty ι] (T : HornTable G M EG cls N)
    (hp : 0 ≤ G.p) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (n : ℕ) (hn : N ≤ n) :
    let u := evolve G M n
    let v := EG.iter G N
    (∀ j x, cls x = j →
      G.p * G.operations.expect (fun b => u.expect fun y =>
        if T.keepL b x y then w (cls (M.op b x y)) else 0) ≤ T.weightedRateL v w j) ∧
    (∀ j y, cls y = j →
      G.p * G.operations.expect (fun b => u.expect fun x =>
        if T.keepR b x y then w (cls (M.op b x y)) else 0) ≤ T.weightedRateR v w j) := by
  let u := evolve G M n
  let v := EG.iter G N
  have expect_sub {Y : Type} (μ : Law Y) (f g : Y → ℝ) :
      μ.expect (fun y => f y - g y) = μ.expect f - μ.expect g := by
    obtain ⟨s, hs⟩ := μ.finite_sum
    rw [hs s (Finset.Subset.refl s), hs s (Finset.Subset.refl s), hs s (Finset.Subset.refl s),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hmwL_nonneg : ∀ b j, 0 ≤ T.maxWeightL w b j := fun b j => by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have h0 : (0 : ℝ) ≤ if T.canL b j i0 then w i0 else 0 := by
      split
      · exact (hw i0).le
      · exact le_rfl
    exact h0.trans (Finset.le_sup' (fun i => if T.canL b j i then w i else 0)
      (Finset.mem_univ i0))
  have hmwR_nonneg : ∀ b j, 0 ≤ T.maxWeightR w b j := fun b j => by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have h0 : (0 : ℝ) ≤ if T.canR b j i0 then w i0 else 0 := by
      split
      · exact (hw i0).le
      · exact le_rfl
    exact h0.trans (Finset.le_sup' (fun i => if T.canR b j i then w i else 0)
      (Finset.mem_univ i0))
  have hL : ∀ j x, cls x = j →
      G.p * G.operations.expect (fun b => u.expect fun y =>
        if T.keepL b x y then w (cls (M.op b x y)) else 0) ≤ T.weightedRateL v w j := by
    intro j x hxj
    unfold weightedRateL
    apply mul_le_mul_of_nonneg_left _ hp
    apply Law.mono; intro b
    let Q : Set X := {y | ∃ e ∈ T.certL b j, 0 < v e ∧ y = EG.val e}
    have hcomp : T.maxWeightL w b j * (1 - u.prob Q) =
        u.expect (fun y => if y ∉ Q then T.maxWeightL w b j else 0) := by
      have hfun : (fun y => if y ∉ Q then T.maxWeightL w b j else 0) =
          (fun y => T.maxWeightL w b j - (if y ∈ Q then (1 : ℝ) else 0) * T.maxWeightL w b j) := by
        funext y; by_cases hy : y ∈ Q <;> simp [hy]
      have hmul_r : u.expect (fun y => (if y ∈ Q then (1 : ℝ) else 0) * T.maxWeightL w b j) =
          u.prob Q * T.maxWeightL w b j := by
        obtain ⟨s, hs⟩ := u.finite_sum
        simp only [hs s (Finset.Subset.refl s), Law.prob, Finset.sum_mul, mul_assoc]
        congr 1; funext y; by_cases hy : y ∈ Q <;> simp [hy]
      rw [hfun, expect_sub, Law.expect_const, hmul_r]
      ring
    have hle1 : u.expect (fun y => if T.keepL b x y then w (cls (M.op b x y)) else 0) ≤
        T.maxWeightL w b j * (1 - u.prob Q) := by
      rw [hcomp]
      apply Law.mono; intro y
      split
      · next hkeep =>
        have hnq : y ∉ Q := by
          intro hq
          apply hkeep
          rwa [hxj]
        have hcan : T.canL b j (cls (M.op b x y)) := by
          have hc := T.canL_sound b x y fun e he hpos hy => hkeep ⟨e, he, hpos, hy⟩
          rwa [hxj] at hc
        simp only [hnq, not_false_eq_true, ↓reduceIte]
        have hle_sup := Finset.le_sup' (f := fun i => if T.canL b j i then w i else 0)
          (Finset.mem_univ (cls (M.op b x y)))
        simp only [hcan, ↓reduceIte] at hle_sup
        exact hle_sup.trans_eq (by unfold maxWeightL; congr 1)
      · split
        · exact hmwL_nonneg b j
        · exact le_rfl
    have hle2 := EG.iter_subset_le_prob G (T.certL b j) hn
    exact hle1.trans (mul_le_mul_of_nonneg_left (by linarith) (hmwL_nonneg b j))
  have hR : ∀ j y, cls y = j →
      G.p * G.operations.expect (fun b => u.expect fun x =>
        if T.keepR b x y then w (cls (M.op b x y)) else 0) ≤ T.weightedRateR v w j := by
    intro j y hyj
    unfold weightedRateR
    apply mul_le_mul_of_nonneg_left _ hp
    apply Law.mono; intro b
    let Q : Set X := {x | ∃ e ∈ T.certR b j, 0 < v e ∧ x = EG.val e}
    have hcomp : T.maxWeightR w b j * (1 - u.prob Q) =
        u.expect (fun x => if x ∉ Q then T.maxWeightR w b j else 0) := by
      have hfun : (fun x => if x ∉ Q then T.maxWeightR w b j else 0) =
          (fun x => T.maxWeightR w b j - (if x ∈ Q then (1 : ℝ) else 0) * T.maxWeightR w b j) := by
        funext x; by_cases hx : x ∈ Q <;> simp [hx]
      have hmul_r : u.expect (fun x => (if x ∈ Q then (1 : ℝ) else 0) * T.maxWeightR w b j) =
          u.prob Q * T.maxWeightR w b j := by
        obtain ⟨s, hs⟩ := u.finite_sum
        simp only [hs s (Finset.Subset.refl s), Law.prob, Finset.sum_mul, mul_assoc]
        congr 1; funext x; by_cases hx : x ∈ Q <;> simp [hx]
      rw [hfun, expect_sub, Law.expect_const, hmul_r]
      ring
    have hle1 : u.expect (fun x => if T.keepR b x y then w (cls (M.op b x y)) else 0) ≤
        T.maxWeightR w b j * (1 - u.prob Q) := by
      rw [hcomp]
      apply Law.mono; intro x
      split
      · next hkeep =>
        have hnq : x ∉ Q := by
          intro hq
          apply hkeep
          rwa [hyj]
        have hcan : T.canR b j (cls (M.op b x y)) := by
          have hc := T.canR_sound b x y fun e he hpos hx => hkeep ⟨e, he, hpos, hx⟩
          rwa [hyj] at hc
        simp only [hnq, not_false_eq_true, ↓reduceIte]
        have hle_sup := Finset.le_sup' (f := fun i => if T.canR b j i then w i else 0)
          (Finset.mem_univ (cls (M.op b x y)))
        simp only [hcan, ↓reduceIte] at hle_sup
        exact hle_sup.trans_eq (by unfold maxWeightR; congr 1)
      · split
        · exact hmwR_nonneg b j
        · exact le_rfl
    have hle2 := EG.iter_subset_le_prob G (T.certR b j) hn
    exact hle1.trans (mul_le_mul_of_nonneg_left (by linarith) (hmwR_nonneg b j))
  exact ⟨hL, hR⟩

/-- End-to-end E-graph subcriticality certificate:
run `N` steps of cold-started forward inside iteration `v = EG.iter G N` on the finite
E-graph, and check for positive class weights `w > 0` and `r < 1` such that
`T.weightedRate v w j ≤ r * w j` for every class `j`. Then `BoundedEntropy G M` holds on `M`. -/
theorem boundedEntropy [Fintype ι] [Nonempty ι]
    (T : HornTable G M EG cls N) (hp : 0 < G.p) (hl : G.p < 1)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hspec : ∀ j : ι, T.weightedRate (EG.iter G N) w j ≤ r * w j) :
    BoundedEntropy G M := by
  classical
  let v := EG.iter G N
  let posE : Finset E := Finset.univ.filter fun e => 0 < v e
  -- Uniform positive lower bound on `v e` for `e ∈ posE` (1 if `posE` is empty).
  let cmin : ℝ := if h : posE.Nonempty then posE.inf' h v else 1
  have hcmin_pos : 0 < cmin := by
    dsimp only [cmin]
    split
    · next h =>
      rw [Finset.lt_inf'_iff]
      intro e he
      exact (Finset.mem_filter.mp he).2
    · exact zero_lt_one
  have hcmin_le_one : cmin ≤ 1 := by
    dsimp only [cmin]
    split
    · next h =>
      obtain ⟨e, he⟩ := h
      exact (Finset.inf'_le v he).trans ((EG.iter_mass_le G N e).trans (Law.mass_le_one _ _))
    · exact le_rfl
  have hcmin_le : ∀ e ∈ posE, cmin ≤ v e := by
    intro e he
    dsimp only [cmin]
    have hne : posE.Nonempty := ⟨e, he⟩
    simp only [hne, ↓reduceDIte]
    exact Finset.inf'_le v he
  let fl : ℝ := min T.floor (cmin * cmin)
  have hfl_pos : 0 < fl := lt_min T.floor_pos (mul_pos hcmin_pos hcmin_pos)
  have hfl_le_one : fl ≤ 1 := (min_le_left _ _).trans T.floor_le_one
  have hslack : 0 ≤ -Real.log fl := neg_nonneg.mpr (Real.log_nonpos hfl_pos.le hfl_le_one)
  have hstep : ∀ n ≥ N,
      weightedEntropy cls w (evolve G M (n + 1)) ≤
        (Finset.univ.sup' Finset.univ_nonempty w) * (productionEntropy G + G.p * (-Real.log fl)) +
          r * weightedEntropy cls w (evolve G M n) := by
    intro n hn
    let u := evolve G M n
    let hitR : B → X → X → Prop := fun b x y =>
      ∃ e ∈ T.certR b (cls y), 0 < v e ∧ x = EG.val e
    let hitL : B → X → X → Prop := fun b x y =>
      ∃ e ∈ T.certL b (cls x), 0 < v e ∧ y = EG.val e
    let F : FiberStep G M u := {
      keepL := fun b x y => ¬ hitL b x y
      keepR := fun b x y => ¬ hitR b x y
      slack := -Real.log fl
      slack_nonneg := hslack
      bound := fun b x y hb hx hy => by
        by_cases hR : hitR b x y
        · by_cases hL : hitL b x y
          · -- Both sides hit positive-mass E-nodes: mass ≥ p * ρ(b) * cmin^2 ≥ p * ρ(b) * fl.
            simp only [hR, hL, not_true_eq_false, ↓reduceIte, add_zero]
            obtain ⟨e1, _, he1_pos, rfl⟩ := hR
            obtain ⟨e2, _, he2_pos, rfl⟩ := hL
            have hm1 : cmin ≤ u.mass (EG.val e1) :=
              (hcmin_le e1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1_pos⟩)).trans
                ((EG.iter_mono G e1 hn).trans (EG.iter_mass_le G n e1))
            have hm2 : cmin ≤ u.mass (EG.val e2) :=
              (hcmin_le e2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2_pos⟩)).trans
                ((EG.iter_mono G e2 hn).trans (EG.iter_mass_le G n e2))
            have hfl_prod : fl ≤ u.mass (EG.val e1) * u.mass (EG.val e2) :=
              (min_le_right _ _).trans (mul_le_mul hm1 hm2 hcmin_pos.le (u.mass_nonneg _))
            have hmass := mass_op_le G M u b (EG.val e1) (EG.val e2)
            have hle : G.p * (G.operations.mass b * fl) ≤
                (step G M u).mass (M.op b (EG.val e1) (EG.val e2)) :=
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfl_prod hb.le) hp.le).trans hmass
            have hlog := Real.log_le_log (mul_pos hp (mul_pos hb hfl_pos)) hle
            rw [Real.log_mul hp.ne' (mul_pos hb hfl_pos).ne',
              Real.log_mul hb.ne' hfl_pos.ne'] at hlog
            linarith
          · -- Right argument absorbed by `e1 ∈ certR b (cls y)`.
            simp only [hR, hL, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
            obtain ⟨e1, he1_mem, _, rfl⟩ := hR
            have hy_mem : y ∈ T.absorbR b e1 := T.memR b (cls y) e1 he1_mem y rfl
            have hmass := mass_op_fiberR_le G M u b (EG.val e1) y (T.absorbR b e1)
              (T.eqR b (cls y) e1 he1_mem y hy_mem)
            have hprob : fl ≤ u.prob (T.absorbR b e1) :=
              (min_le_left _ _).trans (T.probR_ge b (cls y) e1 he1_mem n hn)
            have hle : G.p * (G.operations.mass b * (u.mass (EG.val e1) * fl)) ≤
                (step G M u).mass (M.op b (EG.val e1) y) :=
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hprob hx.le) hb.le) hp.le).trans hmass
            have hlog := Real.log_le_log (mul_pos hp (mul_pos hb (mul_pos hx hfl_pos))) hle
            rw [Real.log_mul hp.ne' (mul_pos hb (mul_pos hx hfl_pos)).ne',
              Real.log_mul hb.ne' (mul_pos hx hfl_pos).ne',
              Real.log_mul hx.ne' hfl_pos.ne'] at hlog
            linarith
        · by_cases hL : hitL b x y
          · -- Left argument absorbed by `e2 ∈ certL b (cls x)`.
            simp only [hR, hL, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
            obtain ⟨e2, he2_mem, _, rfl⟩ := hL
            have hx_mem : x ∈ T.absorbL b e2 := T.memL b (cls x) e2 he2_mem x rfl
            have hmass := mass_op_fiberL_le G M u b x (EG.val e2) (T.absorbL b e2)
              (T.eqL b (cls x) e2 he2_mem x hx_mem)
            have hprob : fl ≤ u.prob (T.absorbL b e2) :=
              (min_le_left _ _).trans (T.probL_ge b (cls x) e2 he2_mem n hn)
            have hle : G.p * (G.operations.mass b * (fl * u.mass (EG.val e2))) ≤
                (step G M u).mass (M.op b x (EG.val e2)) :=
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hprob hy.le) hb.le) hp.le).trans hmass
            have hlog := Real.log_le_log (mul_pos hp (mul_pos hb (mul_pos hfl_pos hy))) hle
            rw [Real.log_mul hp.ne' (mul_pos hb (mul_pos hfl_pos hy)).ne',
              Real.log_mul hb.ne' (mul_pos hfl_pos hy).ne',
              Real.log_mul hfl_pos.ne' hy.ne'] at hlog
            linarith
          · -- Neither side absorbed: default product bound.
            simp only [hR, hL, not_false_eq_true, ↓reduceIte]
            have hmass := mass_op_le G M u b x y
            have hlog := Real.log_le_log (mul_pos hp (mul_pos hb (mul_pos hx hy))) hmass
            rw [Real.log_mul hp.ne' (mul_pos hb (mul_pos hx hy)).ne',
              Real.log_mul hb.ne' (mul_pos hx hy).ne',
              Real.log_mul hx.ne' hy.ne'] at hlog
            linarith
    }
    obtain ⟨hL, hR⟩ := T.survival hp.le w hw n hn
    have hws := weightedEntropy_step_le G M cls u hp hl w hw F
      (T.weightedRateL v w) (T.weightedRateR v w)
      (fun j x h => hL j x h)
      (fun j y h => hR j y h)
    calc
      weightedEntropy cls w (evolve G M (n + 1))
          ≤ (Finset.univ.sup' Finset.univ_nonempty w) * (productionEntropy G + G.p * (-Real.log fl)) +
              ∑ j : ι, T.weightedRate v w j * partEntropy cls u j := hws
      _ ≤ (Finset.univ.sup' Finset.univ_nonempty w) * (productionEntropy G + G.p * (-Real.log fl)) +
              ∑ j : ι, (r * w j) * partEntropy cls u j := by
        apply add_le_add le_rfl
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hspec j) (partEntropy_nonneg cls u j)
      _ = (Finset.univ.sup' Finset.univ_nonempty w) * (productionEntropy G + G.p * (-Real.log fl)) +
              r * weightedEntropy cls w u := by
        rw [weightedEntropy_eq_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
  exact boundedEntropy_of_weighted G M cls w hw
    ((Finset.univ.sup' Finset.univ_nonempty w) * (productionEntropy G + G.p * (-Real.log fl)))
    N hr0 hr1 hstep

end HornTable

end Hstar.Diffusion.Quadratic
