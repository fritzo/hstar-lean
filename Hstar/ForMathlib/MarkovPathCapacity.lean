module

public import Hstar.ForMathlib.MarkovResistance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Resistance of witnessed paths

Positive lower bounds on the directed flow of a simple path certify a
lower bound on its source-to-target capacity. The proof telescopes a
boundary potential along the path and applies weighted Cauchy–Schwarz.
-/

@[expose] public section

namespace Hstar.ReversibleChain

open scoped BigOperators

variable {α : Type*} [Fintype α] (C : ReversibleChain α)

/-- A capacity lower bound from a finite path with certified edge flows.
The sink set may contain additional states. -/
theorem inv_sum_inv_le_capacity_of_path {B : Set α} (p : ℕ → α) {n : ℕ}
    (outside : p 0 ∉ B) (ends : p n ∈ B) (simple : Set.InjOn p (Set.Iic n))
    (b : ℕ → ℝ) (pos : ∀ i < n, 0 < b i)
    (edge : ∀ i < n, b i ≤ C.flow (p i) (p (i + 1))) :
    (∑ i ∈ Finset.range n, (b i)⁻¹)⁻¹ ≤ C.capacity {p 0} B := by
  classical
  have disjoint : Disjoint ({p 0} : Set α) B := Set.disjoint_singleton_left.mpr outside
  obtain ⟨v, eq, _⟩ := C.exists_equilibrium disjoint
  rw [C.capacity_eq_of_equilibrium eq]
  let drop (i : ℕ) := v (p i) - v (p (i + 1))
  let used (i : ℕ) := b i * drop i ^ 2
  have mass : 0 < ∑ i ∈ Finset.range n, (b i)⁻¹ := by
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h => outside (h ▸ ends))
    exact Finset.sum_pos' (fun i hi => (inv_pos.mpr (pos i (Finset.mem_range.mp hi))).le)
      ⟨0, Finset.mem_range.mpr hn, inv_pos.mpr (pos 0 hn)⟩
  have telescopes : ∑ i ∈ Finset.range n, drop i = 1 := by
    change ∑ i ∈ Finset.range n, (v (p i) - v (p (i + 1))) = 1
    rw [Finset.sum_range_sub', eq.1.1 _ (Set.mem_singleton _), eq.1.2 _ ends, sub_zero]
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range n)
    (r := drop) (f := fun i => (b i)⁻¹) (g := used)
    (fun i hi => (inv_pos.mpr (pos i (Finset.mem_range.mp hi))).le)
    (fun i hi => mul_nonneg (pos i (Finset.mem_range.mp hi)).le (sq_nonneg _))
    (fun i hi => by
      unfold used
      rw [← mul_assoc, inv_mul_cancel₀ (pos i (Finset.mem_range.mp hi)).ne', one_mul])
  let loc := fun i : ℕ => (p i, p (i + 1))
  let forward := (Finset.range n).image loc
  let backward := (Finset.range n).image (Prod.swap ∘ loc)
  let energy (e : α × α) := C.flow e.1 e.2 * (v e.1 - v e.2) ^ 2
  have forwardBound : ∑ i ∈ Finset.range n, used i ≤ ∑ e ∈ forward, energy e := calc
    _ ≤ ∑ i ∈ Finset.range n, energy (loc i) := by
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (edge i (Finset.mem_range.mp hi)) (sq_nonneg _)
    _ = _ := by
      symm
      apply Finset.sum_image
      intro i hi j hj h
      exact simple (le_of_lt (Finset.mem_range.mp hi)) (le_of_lt (Finset.mem_range.mp hj)) (congrArg Prod.fst h)
  have symm (e : α × α) : energy e.swap = energy e := by
    simp only [energy, Prod.fst_swap, Prod.snd_swap, C.flow_symm e.2 e.1]
    ring
  have equalEnergies : ∑ e ∈ backward, energy e = ∑ e ∈ forward, energy e := by
    change ∑ e ∈ (Finset.range n).image (Prod.swap ∘ loc), energy e = ∑ e ∈ forward, energy e
    rw [← Finset.image_image]
    exact (Finset.sum_image (fun _ _ _ _ eq => Prod.swap_injective eq)).trans
      (Finset.sum_congr rfl fun e _ => symm e)
  have disjointEdges : Disjoint forward backward := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp he'
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have a : j + 1 = i := simple (Nat.succ_le_of_lt hj') (le_of_lt hi') (congrArg Prod.fst ej)
    have b : j = i + 1 := simple (le_of_lt hj') (Nat.succ_le_of_lt hi') (congrArg Prod.snd ej)
    omega
  have sumBound : ∑ i ∈ Finset.range n, used i ≤ C.dirichlet v v := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
    calc
      _ ≤ 2 * ∑ e ∈ forward, energy e := mul_le_mul_of_nonneg_left forwardBound (by norm_num)
      _ = ∑ e ∈ forward ∪ backward, energy e := by
        rw [Finset.sum_union disjointEdges, equalEnergies, two_mul]
      _ ≤ ∑ e : α × α, energy e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ =>
          mul_nonneg (C.flow_nonneg e.1 e.2) (sq_nonneg _)
      _ = _ := by
        rw [Fintype.sum_prod_type, dirichlet, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num)]
        simp only [energy, sq]
  rw [telescopes, one_pow] at cs
  rw [inv_le_iff_one_le_mul₀ mass, mul_comm]
  exact cs.trans (mul_le_mul_of_nonneg_left sumBound mass.le)

/-- A finite hitting solution obeys the corresponding upper bound from
the source. -/
theorem hitting_le_sum_inv_of_path {B : Set α} (p : ℕ → α) {n : ℕ}
    (outside : p 0 ∉ B) (ends : p n ∈ B) (simple : Set.InjOn p (Set.Iic n))
    (b : ℕ → ℝ) (pos : ∀ i < n, 0 < b i)
    (edge : ∀ i < n, b i ≤ C.flow (p i) (p (i + 1))) {h : α → ℝ}
    (hit : C.IsHittingSolution B h) :
    h (p 0) ≤ ∑ i ∈ Finset.range n, (b i)⁻¹ := by
  have lower := C.inv_sum_inv_le_capacity_of_path p outside ends simple b pos edge
  have hn : 0 < n := Nat.pos_of_ne_zero (fun hn => outside (hn ▸ ends))
  have positive : 0 < ∑ i ∈ Finset.range n, (b i)⁻¹ :=
    Finset.sum_pos' (fun i hi => (inv_pos.mpr (pos i (Finset.mem_range.mp hi))).le)
      ⟨0, Finset.mem_range.mpr hn, inv_pos.mpr (pos 0 hn)⟩
  exact (C.hitting_le_inv_capacity outside hit ((inv_pos.mpr positive).trans_le lower)).trans
    ((inv_anti₀ (inv_pos.mpr positive) lower).trans_eq (inv_inv _))

end Hstar.ReversibleChain
