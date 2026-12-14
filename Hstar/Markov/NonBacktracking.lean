module

public import Hstar.Markov.Compression
public import Hstar.Markov.EdgeLift
public import Hstar.Markov.Hitting
public import Hstar.Markov.OracleKernel
import Mathlib.Algebra.BigOperators.Field
import Hstar.Markov.OracleSchedule
import Mathlib.Data.ZMod.Basic

/-!
# Non-backtracking edge-transfer walks and lifted conditional refresh

This module formalizes Conjecture C4 (Markov layer) from
`doc/fiber-entropy-conjectures.md`:

1. **General weighted non-backtracking kernel with exact bounce-back**
   (`ReversibleChain.nonBacktrackingKernel`): for any finite reversible chain
   `C : ReversibleChain α`, we construct an explicit stochastic kernel on the
   directed-edge space `C.PositiveEdge` that satisfies skew-detailed-balance
   with respect to edge reversal (`nonBacktrackingKernel_skew_balance`) and
   preserves the exact edge-flow stationary law `C.edgeFlowMass` whose source
   and target marginals are `C.mass` (`nonBacktrackingKernel_stationary`).
   Every non-backtracking transition is boosted relative to `C.kernel`
   (`nonBacktrackingKernel_ge_reversible`), backtracking is weakly reduced
   (`nonBacktrackingKernel_backtrack_le`), and whenever all `d ≥ 2` outgoing
   edges at a vertex carry equal flow, the kernel equals `C.hashimoto / (d - 1)`
   with zero backtracking (`nonBacktrackingKernel_eq_hashimoto_div`).
2. **Quantitative `O(n)` vs. `Θ(n^2)` speedup on the `2n`-cycle**
   (`cycleChain_midpoint_separation`): on the reversible nearest-neighbor cycle
   `cycleChain (2 * n)` (`2 ≤ n`), the lifted non-backtracking walk preserves
   the exact same uniform vertex stationary law `(2 * n)⁻¹`, while hitting `0`
   from the antipodal midpoint `n` in exact time `n` versus `n^2` for the
   reversible walk.
3. **Lifted class-conditional refresh + non-backtracking**
   (`ReversibleChain.nonBacktrackingRefreshKernel`): mixing
   `nonBacktrackingKernel` with class-conditional edge refresh preserves the
   exact edge-flow stationary law (and exact class-tilted posterior law for any
   class-dependent loss `ℓ`, `tilt_nonBacktrackingRefreshKernel_stationary`),
   never increases relative entropy (`nonBacktrackingRefreshKernel_densityEntropy_le`),
   and recovers at least `r * (1 - r)` times the quotient transition probability
   in two steps from *any* directed edge
   (`nonBacktrackingRefreshKernel_twoStep_class_ge`).
-/

@[expose] public section

open scoped BigOperators

namespace Hstar.OracleKernel

variable {α : Type*} [Fintype α]

/-- View a reversible chain as a general finite Markov kernel. -/
noncomputable def ofReversible (C : ReversibleChain α) : OracleKernel α where
  step := C.kernel
  nonneg := C.kernel_nonneg
  row_sum := C.kernel_sum

theorem ofReversible_stationary (C : ReversibleChain α) :
    (ofReversible C).IsStationary C.mass := by
  funext y
  exact C.stationary y

/-- Convex combination of two finite Markov kernels. -/
noncomputable def mix (P Q : OracleKernel α) (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    OracleKernel α where
  step x y := (1 - r) * P.step x y + r * Q.step x y
  nonneg x y := add_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (P.nonneg x y))
    (mul_nonneg hr (Q.nonneg x y))
  row_sum x := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, P.row_sum, Q.row_sum, mul_one]
    ring

theorem IsStationary.mix {P Q : OracleKernel α} {p : α → ℝ}
    (hP : P.IsStationary p) (hQ : Q.IsStationary p)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (P.mix Q r hr hr₁).IsStationary p := by
  funext y
  change (∑ x, p x * ((1 - r) * P.step x y + r * Q.step x y)) = p y
  have hsplit : (∑ x, p x * ((1 - r) * P.step x y + r * Q.step x y)) =
      (1 - r) * P.push p y + r * Q.push p y := by
    unfold push
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit, congrFun hP y, congrFun hQ y]
  ring

/-- First-step hitting equations for a general (possibly irreversible) kernel. -/
def IsHittingSolution (P : OracleKernel α) (target : Set α) (h : α → ℝ) : Prop :=
  (∀ x ∈ target, h x = 0) ∧ (∀ x ∉ target, h x = 1 + ∑ y, P.step x y * h y)

section Survival

variable [DecidableEq α] (P : OracleKernel α) (target : Finset α)

/-- Probability of staying outside `target` through step `n`, including time zero. -/
noncomputable def survival : ℕ → α → ℝ
  | 0, x => if x ∈ target then 0 else 1
  | n + 1, x => if x ∈ target then 0 else ∑ y ∈ targetᶜ, P.step x y * survival n y

/-- Probability of hitting `target` by step `n`. -/
noncomputable def hitBy (n : ℕ) (x : α) : ℝ := 1 - P.survival target n x

theorem survival_eq_zero {x : α} (hx : x ∈ target) (n : ℕ) : P.survival target n x = 0 := by
  cases n <;> simp only [survival, ite_eq_left hx]

theorem survival_nonneg (n : ℕ) (x : α) : 0 ≤ P.survival target n x := by
  induction n generalizing x with
  | zero => by_cases hx : x ∈ target <;> simp [survival, hx]
  | succ n ih =>
    by_cases hx : x ∈ target
    · rw [P.survival_eq_zero target hx]
    · simp only [survival, ite_eq_right hx]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (P.nonneg x y) (ih y)

theorem survival_le_one (n : ℕ) (x : α) : P.survival target n x ≤ 1 := by
  induction n generalizing x with
  | zero => by_cases hx : x ∈ target <;> simp [survival, hx]
  | succ n ih =>
    by_cases hx : x ∈ target
    · simp [survival, hx]
    · rw [survival, ite_eq_right hx, ← P.row_sum x]
      calc
        _ ≤ ∑ y ∈ targetᶜ, P.step x y :=
          Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (P.nonneg x y) (ih y)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun y _ _ => P.nonneg x y)

theorem hitBy_nonneg (n : ℕ) (x : α) : 0 ≤ P.hitBy target n x :=
  sub_nonneg.mpr (P.survival_le_one target n x)

theorem hitBy_eq_one {x : α} (hx : x ∈ target) (n : ℕ) : P.hitBy target n x = 1 := by
  simp [hitBy, P.survival_eq_zero target hx]

theorem hitBy_succ_of_not_mem {x : α} (hx : x ∉ target) (n : ℕ) :
    P.hitBy target (n + 1) x = ∑ y, P.step x y * P.hitBy target n y := by
  simp only [hitBy, survival, ite_eq_right hx, mul_sub, mul_one, Finset.sum_sub_distrib, P.row_sum]
  congr 1
  have zero : ∑ y ∈ target, P.step x y * P.survival target n y = 0 :=
    Finset.sum_eq_zero fun y hy => by rw [P.survival_eq_zero target hy, mul_zero]
  rw [← Finset.sum_add_sum_compl target (fun y => P.step x y * P.survival target n y),
    zero, zero_add]

/-- A two-step witness lower-bounds hitting probability by time two. -/
theorem mul_step_le_hitBy_two (x z : α) {y : α} (hy : y ∈ target) :
    P.step x z * P.step z y ≤ P.hitBy target 2 x := by
  have leOne (s t : α) : P.step s t ≤ 1 := by
    rw [← P.row_sum s]
    exact Finset.single_le_sum (fun u _ => P.nonneg s u) (Finset.mem_univ t)
  by_cases hx : x ∈ target
  · rw [P.hitBy_eq_one target hx]
    exact (mul_le_of_le_one_right (P.nonneg x z) (leOne z y)).trans (leOne x z)
  · rw [show (2 : ℕ) = 1 + 1 by decide, P.hitBy_succ_of_not_mem target hx]
    refine le_trans (b := P.step x z * P.hitBy target 1 z)
      (mul_le_mul_of_nonneg_left ?_ (P.nonneg x z)) ?_
    · by_cases hz : z ∈ target
      · rw [P.hitBy_eq_one target hz]
        exact leOne z y
      · rw [show (1 : ℕ) = 0 + 1 by decide, P.hitBy_succ_of_not_mem target hz]
        have single := Finset.single_le_sum (f := fun w => P.step z w * P.hitBy target 0 w)
          (fun w _ => mul_nonneg (P.nonneg z w) (P.hitBy_nonneg target 0 w)) (Finset.mem_univ y)
        simpa only [P.hitBy_eq_one target hy, mul_one] using single
    · exact Finset.single_le_sum
        (fun w _ => mul_nonneg (P.nonneg x w) (P.hitBy_nonneg target 1 w)) (Finset.mem_univ z)

/-- A uniform block hitting probability yields geometric survival decay at block boundaries. -/
theorem survival_mul_le_geometric (m : ℕ) {δ : ℝ} (hδ : δ ≤ 1)
    (block : ∀ x, δ ≤ P.hitBy target m x) (k : ℕ) (x : α) :
    P.survival target (m * k) x ≤ (1 - δ) ^ k := by
  have combine (a b : ℕ) {r : ℝ} (hr : 0 ≤ r) (bound : ∀ z, P.survival target a z ≤ r) (x : α) :
      P.survival target (a + b) x ≤ r * P.survival target b x := by
    induction b generalizing x with
    | zero =>
      by_cases hx : x ∈ target
      · simp [P.survival_eq_zero target hx]
      · simpa [survival, hx, Nat.add_zero] using bound x
    | succ b ih =>
      by_cases hx : x ∈ target
      · simp [P.survival_eq_zero target hx]
      · simp only [survival, ite_eq_right hx, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [mul_left_comm r]
        exact mul_le_mul_of_nonneg_left (ih z) (P.nonneg x z)
  induction k generalizing x with
  | zero => simpa using P.survival_le_one target 0 x
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    refine (combine (m * k) m (pow_nonneg (sub_nonneg.mpr hδ) _) ih x).trans ?_
    exact mul_le_mul_of_nonneg_left (by have h := block x; unfold hitBy at h; linarith)
      (pow_nonneg (sub_nonneg.mpr hδ) _)

end Survival

end Hstar.OracleKernel

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β]

/-! ### 1. Directed edges, Hashimoto matrix, and weighted non-backtracking kernel -/

section NonBacktracking

variable (C : ReversibleChain α)

/-- Target (destination) vertex of an oriented edge. -/
def edgeTarget (e : C.PositiveEdge) : α := e.val.2

/-- Stationary flow mass of an oriented edge. -/
noncomputable def edgeFlowMass (e : C.PositiveEdge) : ℝ := C.flow e.val.1 e.val.2

theorem edgeFlowMass_pos (e : C.PositiveEdge) : 0 < C.edgeFlowMass e := e.property

theorem edgeFlowMass_reverseEdge (e : C.PositiveEdge) :
    C.edgeFlowMass (C.reverseEdge e) = C.edgeFlowMass e :=
  C.flow_symm e.val.2 e.val.1

theorem edgeFlowMass_eq_edgeLift_mass : C.edgeFlowMass = C.edgeLift.mass := by
  classical
  funext e
  rw [← C.edgeLift.flow_sum e]
  simp_rw [C.edgeLift_flow]
  simp [edgeFlowMass]

theorem edgeTarget_surjective : Function.Surjective C.edgeTarget := by
  intro a
  obtain ⟨e, he⟩ := C.edgeSource_surjective a
  exact ⟨C.reverseEdge e, he⟩

private theorem sum_pos_flow_support' (f : α × α → ℝ) (zero : ∀ p, C.flow p.1 p.2 = 0 → f p = 0) :
    (∑ p : C.PositiveEdge, f p.val) = ∑ p : α × α, f p := by
  classical
  let enabled (p : α × α) := 0 < C.flow p.1 p.2
  have absent : ∑ p ∈ Finset.univ.filter (fun p => ¬enabled p), f p = 0 :=
    Finset.sum_eq_zero fun p hp => zero p (le_antisymm
      (le_of_not_gt (Finset.mem_filter.mp hp).2) (C.flow_nonneg _ _))
  calc
    _ = ∑ p ∈ Finset.univ.filter enabled, f p := (Finset.sum_subtype _ (by simp [enabled]) _).symm
    _ = (∑ p ∈ Finset.univ.filter enabled, f p) + ∑ p ∈ Finset.univ.filter (fun p => ¬enabled p), f p := by
      rw [absent, add_zero]
    _ = _ := Finset.sum_filter_add_sum_filter_not _ _ _

/-- Ordinary resampling of an outgoing edge at a vertex. -/
noncomputable def outgoing (v : α) (e : C.PositiveEdge) : ℝ := by
  classical
  exact if v = e.val.1 then C.kernel e.val.1 e.val.2 else 0

theorem outgoing_sum (v : α) (f : α → ℝ) :
    ∑ e, C.outgoing v e * f e.val.2 = ∑ w, C.kernel v w * f w := by
  classical
  unfold outgoing
  rw [C.sum_pos_flow_support' (fun p => (if v = p.1 then C.kernel p.1 p.2 else 0) * f p.2)
    (by intro p h; simp [kernel, h]), Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem sum_edgeFlowMass_source (a : α) :
    sumFiber C.edgeSource C.edgeFlowMass a = C.mass a := by
  classical
  rw [sumFiber, Finset.sum_filter]
  change (∑ p : C.PositiveEdge, if p.val.1 = a then C.flow p.val.1 p.val.2 else 0) = C.mass a
  rw [C.sum_pos_flow_support' (fun p => if p.1 = a then C.flow p.1 p.2 else 0) (by intro p h; simp [h]),
    Fintype.sum_prod_type]
  calc
    _ = ∑ x : α, if x = a then ∑ y : α, C.flow x y else 0 := Finset.sum_congr rfl fun x _ => by
      split_ifs <;> simp
    _ = _ := by simp [C.flow_sum]

theorem sum_edgeFlowMass_target (a : α) :
    sumFiber C.edgeTarget C.edgeFlowMass a = C.mass a := by
  classical
  rw [sumFiber, Finset.sum_filter]
  change (∑ p : C.PositiveEdge, if p.val.2 = a then C.flow p.val.1 p.val.2 else 0) = C.mass a
  rw [C.sum_pos_flow_support' (fun p => if p.2 = a then C.flow p.1 p.2 else 0) (by intro p h; simp [h]),
    Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ y : α, if y = a then ∑ x : α, C.flow x y else 0 := Finset.sum_congr rfl fun y _ => by
      split_ifs <;> simp
    _ = _ := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [C.flow_symm _ a]
      exact C.flow_sum a

theorem sum_edgeFlowMass_class (q : α → β) (hq : Function.Surjective q) (b : β) :
    sumFiber (q ∘ C.edgeTarget) C.edgeFlowMass b = (C.quotient q hq).mass b := by
  classical
  rw [sumFiber, Finset.sum_filter]
  change (∑ p : C.PositiveEdge, if q p.val.2 = b then C.flow p.val.1 p.val.2 else 0) = _
  rw [C.sum_pos_flow_support' (fun p => if q p.2 = b then C.flow p.1 p.2 else 0) (by intro p h; simp [h]),
    Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ y : α, ∑ x : α, if q y = b then C.flow x y else 0) =
    sumFiber q C.mass b
  rw [sumFiber, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : q y = b
  · simp only [hy, ite_true]
    simp_rw [C.flow_symm _ y]
    exact C.flow_sum y
  · simp [hy]

/-- The Hashimoto non-backtracking edge-adjacency matrix on `C.PositiveEdge`:
entry `(e₁, e₂)` is `1` when `e₁ = (u, v)`, `e₂ = (v, w)`, and `u ≠ w`, and `0` otherwise. -/
noncomputable def hashimoto (e₁ e₂ : C.PositiveEdge) : ℝ := by
  classical
  exact if e₁.val.2 = e₂.val.1 ∧ e₁.val.1 ≠ e₂.val.2 then 1 else 0

private theorem kernel_add_le_one {v u w : α} (hne : u ≠ w) :
    C.kernel v u + C.kernel v w ≤ 1 := by
  classical
  rw [← C.kernel_sum v]
  have hpair : C.kernel v u + C.kernel v w = ∑ z ∈ ({u, w} : Finset α), C.kernel v z := by
    rw [Finset.sum_pair hne]
  rw [hpair]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => C.kernel_nonneg v z

private theorem one_sub_min_kernel_pos {v u w : α} (hne : u ≠ w) :
    0 < 1 - min (C.kernel v u) (C.kernel v w) := by
  have hsum := C.kernel_add_le_one (v := v) hne
  have hmin : min (C.kernel v u) (C.kernel v w) ≤ 1 / 2 := by
    rcases le_total (C.kernel v u) (C.kernel v w) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  linarith

/-- Off-diagonal (non-backtracking) transition probability from `(u, v)` to `(v, w)` with `u ≠ w`. -/
noncomputable def nbForward (v u w : α) : ℝ :=
  C.kernel v w / (1 - min (C.kernel v u) (C.kernel v w))

private theorem nbForward_nonneg {v u w : α} (hne : u ≠ w) : 0 ≤ C.nbForward v u w :=
  div_nonneg (C.kernel_nonneg v w) (C.one_sub_min_kernel_pos hne).le

private theorem sum_nbForward_le_one (v u : α) :
    (open scoped Classical in ∑ w ∈ Finset.univ.erase u, C.nbForward v u w) ≤ 1 := by
  classical
  by_cases h1 : C.kernel v u = 1
  · have hzero : ∀ w ∈ Finset.univ.erase u, C.kernel v w = 0 := by
      intro w hw
      have hne : u ≠ w := (Finset.mem_erase.mp hw).1.symm
      have hsum := C.kernel_add_le_one (v := v) hne
      linarith [C.kernel_nonneg v w]
    have hsum0 : ∑ w ∈ Finset.univ.erase u, C.nbForward v u w = 0 :=
      Finset.sum_eq_zero fun w hw => by simp [nbForward, hzero w hw]
    linarith
  · have hle : C.kernel v u ≤ 1 := by
      rw [← C.kernel_sum v]
      exact Finset.single_le_sum (fun z _ => C.kernel_nonneg v z) (Finset.mem_univ u)
    have hpos : 0 < 1 - C.kernel v u := sub_pos.mpr (lt_of_le_of_ne hle h1)
    have hsum_compl : ∑ w ∈ Finset.univ.erase u, C.kernel v w = 1 - C.kernel v u := by
      have hsplit := Finset.sum_erase_add (s := Finset.univ) (C.kernel v) (Finset.mem_univ u)
      rw [C.kernel_sum v] at hsplit
      linarith
    calc
      ∑ w ∈ Finset.univ.erase u, C.nbForward v u w
          ≤ ∑ w ∈ Finset.univ.erase u, C.kernel v w / (1 - C.kernel v u) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hne : u ≠ w := (Finset.mem_erase.mp hw).1.symm
            exact div_le_div_of_nonneg_left (C.kernel_nonneg v w) hpos
              (sub_le_sub_left (min_le_left _ _) 1)
      _ = (∑ w ∈ Finset.univ.erase u, C.kernel v w) / (1 - C.kernel v u) := (Finset.sum_div _ _ _).symm
      _ = (1 - C.kernel v u) / (1 - C.kernel v u) := by rw [hsum_compl]
      _ = 1 := div_self hpos.ne'

private theorem sum_nbForward_posEdges (e₁ : C.PositiveEdge) :
    (open scoped Classical in
      ∑ e₂ : C.PositiveEdge,
        if e₁.val.2 = e₂.val.1 ∧ e₁.val.1 ≠ e₂.val.2 then C.nbForward e₁.val.2 e₁.val.1 e₂.val.2 else 0) =
      (open scoped Classical in ∑ w ∈ Finset.univ.erase e₁.val.1, C.nbForward e₁.val.2 e₁.val.1 w) := by
  classical
  let v := e₁.val.2
  let u := e₁.val.1
  have hzero : ∀ p : α × α, C.flow p.1 p.2 = 0 →
      (if v = p.1 ∧ u ≠ p.2 then C.nbForward v u p.2 else 0) = 0 := by
    intro p hp
    by_cases h : v = p.1 ∧ u ≠ p.2
    · rw [ite_eq_left h, nbForward]
      have hk : C.kernel v p.2 = 0 := by rw [kernel, h.1, hp, zero_div]
      rw [hk, zero_div]
    · rw [ite_eq_right h]
  rw [C.sum_pos_flow_support' (fun p => if v = p.1 ∧ u ≠ p.2 then C.nbForward v u p.2 else 0) hzero,
    Fintype.sum_prod_type]
  have hcollapse : (∑ x : α, ∑ y : α, if v = x ∧ u ≠ y then C.nbForward v u y else 0) =
      ∑ y : α, if u ≠ y then C.nbForward v u y else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases huy : u ≠ y
    · simp [huy]
    · simp [huy]
  rw [hcollapse, ← Finset.sum_filter]
  congr 1
  ext w
  simp [Finset.mem_filter, Finset.mem_erase, u, ne_comm]

/-- Weighted non-backtracking Markov kernel on `C.PositiveEdge` with exact bounce-back.
For `e₁ = (u, v)` and `e₂ = (v, w)`:
- if `u ≠ w` (non-backtracking), moves with boosted probability
  `C.kernel v w / (1 - min (C.kernel v u) (C.kernel v w))`;
- if `u = w` (exact bounce-back `e₂ = C.reverseEdge e₁`), absorbs the remaining
  row probability `1 - ∑_{w ≠ u} nbForward v u w ≥ 0`. -/
noncomputable def nonBacktrackingKernel : OracleKernel C.PositiveEdge where
  step e₁ e₂ := by
    classical
    exact
      if e₁.val.2 = e₂.val.1 then
        if e₁.val.1 ≠ e₂.val.2 then C.nbForward e₁.val.2 e₁.val.1 e₂.val.2
        else 1 - ∑ w ∈ Finset.univ.erase e₁.val.1, C.nbForward e₁.val.2 e₁.val.1 w
      else 0
  nonneg e₁ e₂ := by
    classical
    split_ifs with h1 h2
    · exact C.nbForward_nonneg h2
    · exact sub_nonneg.mpr (C.sum_nbForward_le_one e₁.val.2 e₁.val.1)
    · exact le_rfl
  row_sum e₁ := by
    classical
    have hsplit : ∀ e₂ : C.PositiveEdge,
        (if e₁.val.2 = e₂.val.1 then
          if e₁.val.1 ≠ e₂.val.2 then C.nbForward e₁.val.2 e₁.val.1 e₂.val.2
          else 1 - ∑ w ∈ Finset.univ.erase e₁.val.1, C.nbForward e₁.val.2 e₁.val.1 w
        else 0) =
        (if e₁.val.2 = e₂.val.1 ∧ e₁.val.1 ≠ e₂.val.2 then C.nbForward e₁.val.2 e₁.val.1 e₂.val.2 else 0) +
        (if e₂ = C.reverseEdge e₁ then
          1 - ∑ w ∈ Finset.univ.erase e₁.val.1, C.nbForward e₁.val.2 e₁.val.1 w else 0) := by
      intro e₂
      by_cases h1 : e₁.val.2 = e₂.val.1
      · by_cases h2 : e₁.val.1 ≠ e₂.val.2
        · have hne : e₂ ≠ C.reverseEdge e₁ := fun heq => h2 (by
            have := congrArg (fun p : C.PositiveEdge => p.val.2) heq
            exact this.symm)
          simp [h1, h2, hne]
        · push Not at h2
          have heq : e₂ = C.reverseEdge e₁ := Subtype.ext (Prod.ext h1.symm h2.symm)
          simp [h1, h2, heq]
      · have hne : e₂ ≠ C.reverseEdge e₁ := fun heq => h1 (by
          have := congrArg (fun p : C.PositiveEdge => p.val.1) heq
          exact this.symm)
        simp [h1, hne]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      C.sum_nbForward_posEdges e₁]
    ring

theorem nonBacktrackingKernel_step_of_ne {e₁ e₂ : C.PositiveEdge}
    (hconn : e₁.val.2 = e₂.val.1) (hnb : e₁.val.1 ≠ e₂.val.2) :
    C.nonBacktrackingKernel.step e₁ e₂ =
      C.kernel e₁.val.2 e₂.val.2 / (1 - min (C.kernel e₁.val.2 e₁.val.1) (C.kernel e₁.val.2 e₂.val.2)) := by
  classical
  simp [nonBacktrackingKernel, nbForward, hconn, hnb]

theorem nonBacktrackingKernel_step_of_not_conn {e₁ e₂ : C.PositiveEdge}
    (hconn : e₁.val.2 ≠ e₂.val.1) :
    C.nonBacktrackingKernel.step e₁ e₂ = 0 := by
  classical
  simp [nonBacktrackingKernel, hconn]

theorem nonBacktrackingKernel_step_reverse (e : C.PositiveEdge) :
    C.nonBacktrackingKernel.step e (C.reverseEdge e) =
      1 - (open scoped Classical in ∑ w ∈ Finset.univ.erase e.val.1, C.nbForward e.val.2 e.val.1 w) := by
  classical
  simp [nonBacktrackingKernel, reverseEdge]

/-- **Skew-detailed-balance** with respect to edge reversal:
`π(e₁) * B(e₁, e₂) = π(e₂) * B(rev e₂, rev e₁)` for every pair of directed edges. -/
theorem nonBacktrackingKernel_skew_balance (e₁ e₂ : C.PositiveEdge) :
    C.edgeFlowMass e₁ * C.nonBacktrackingKernel.step e₁ e₂ =
      C.edgeFlowMass e₂ * C.nonBacktrackingKernel.step (C.reverseEdge e₂) (C.reverseEdge e₁) := by
  classical
  by_cases h1 : e₁.val.2 = e₂.val.1
  · by_cases h2 : e₁.val.1 ≠ e₂.val.2
    · have hconn' : (C.reverseEdge e₂).val.2 = (C.reverseEdge e₁).val.1 := h1.symm
      have hnb' : (C.reverseEdge e₂).val.1 ≠ (C.reverseEdge e₁).val.2 := h2.symm
      rw [C.nonBacktrackingKernel_step_of_ne h1 h2, C.nonBacktrackingKernel_step_of_ne hconn' hnb']
      simp only [edgeFlowMass, reverseEdge, Prod.swap, kernel, h1, min_comm]
      have hflow1 : C.flow e₁.val.1 e₂.val.1 = C.flow e₂.val.1 e₁.val.1 := C.flow_symm _ _
      rw [hflow1]
      ring
    · push Not at h2
      have heq : e₂ = C.reverseEdge e₁ := Subtype.ext (Prod.ext h1.symm h2.symm)
      subst heq
      rw [C.reverseEdge_reverseEdge, C.edgeFlowMass_reverseEdge]
  · have h1' : (C.reverseEdge e₂).val.2 ≠ (C.reverseEdge e₁).val.1 := fun h => h1 h.symm
    rw [C.nonBacktrackingKernel_step_of_not_conn h1,
      C.nonBacktrackingKernel_step_of_not_conn h1', mul_zero, mul_zero]

/-- **Exact stationarity** of the weighted non-backtracking kernel for the edge-flow
distribution `C.edgeFlowMass` (whose vertex marginal is `C.mass`). -/
theorem nonBacktrackingKernel_stationary :
    C.nonBacktrackingKernel.IsStationary C.edgeFlowMass := by
  funext e₂
  unfold OracleKernel.push
  calc
    ∑ e₁ : C.PositiveEdge, C.edgeFlowMass e₁ * C.nonBacktrackingKernel.step e₁ e₂
        = ∑ e₁ : C.PositiveEdge,
            C.edgeFlowMass e₂ * C.nonBacktrackingKernel.step (C.reverseEdge e₂) (C.reverseEdge e₁) :=
          Finset.sum_congr rfl fun e₁ _ => C.nonBacktrackingKernel_skew_balance e₁ e₂
    _ = C.edgeFlowMass e₂ *
          ∑ e₁ : C.PositiveEdge, C.nonBacktrackingKernel.step (C.reverseEdge e₂) (C.reverseEdge e₁) := by
          rw [← Finset.mul_sum]
    _ = C.edgeFlowMass e₂ *
          ∑ e₁ : C.PositiveEdge, C.nonBacktrackingKernel.step (C.reverseEdge e₂) e₁ := by
          congr 1
          exact Equiv.sum_comp (Equiv.mk C.reverseEdge C.reverseEdge
            C.reverseEdge_reverseEdge C.reverseEdge_reverseEdge)
            (fun e => C.nonBacktrackingKernel.step (C.reverseEdge e₂) e)
    _ = C.edgeFlowMass e₂ := by rw [C.nonBacktrackingKernel.row_sum, mul_one]

/-- Every non-backtracking transition is boosted relative to the reversible kernel `C.kernel`. -/
theorem nonBacktrackingKernel_ge_reversible {e₁ e₂ : C.PositiveEdge}
    (hconn : e₁.val.2 = e₂.val.1) (hnb : e₁.val.1 ≠ e₂.val.2) :
    C.kernel e₂.val.1 e₂.val.2 ≤ C.nonBacktrackingKernel.step e₁ e₂ := by
  rw [C.nonBacktrackingKernel_step_of_ne hconn hnb, ← hconn]
  have hden_pos : 0 < 1 - min (C.kernel e₁.val.2 e₁.val.1) (C.kernel e₁.val.2 e₂.val.2) :=
    C.one_sub_min_kernel_pos hnb
  have hden_le : 1 - min (C.kernel e₁.val.2 e₁.val.1) (C.kernel e₁.val.2 e₂.val.2) ≤ 1 := by
    linarith [le_min (C.kernel_nonneg e₁.val.2 e₁.val.1) (C.kernel_nonneg e₁.val.2 e₂.val.2)]
  exact (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right (C.kernel_nonneg _ _) hden_le)

/-- Backtracking probability never exceeds the reversible return probability `C.kernel v u`. -/
theorem nonBacktrackingKernel_backtrack_le (e : C.PositiveEdge) :
    C.nonBacktrackingKernel.step e (C.reverseEdge e) ≤ C.kernel e.val.2 e.val.1 := by
  classical
  rw [C.nonBacktrackingKernel_step_reverse]
  have hsum_compl : ∑ w ∈ Finset.univ.erase e.val.1, C.kernel e.val.2 w = 1 - C.kernel e.val.2 e.val.1 := by
    have hsplit := Finset.sum_erase_add (s := Finset.univ) (C.kernel e.val.2) (Finset.mem_univ e.val.1)
    rw [C.kernel_sum e.val.2] at hsplit
    linarith
  have hge : ∑ w ∈ Finset.univ.erase e.val.1, C.kernel e.val.2 w ≤
      ∑ w ∈ Finset.univ.erase e.val.1, C.nbForward e.val.2 e.val.1 w := by
    refine Finset.sum_le_sum fun w hw => ?_
    have hne : e.val.1 ≠ w := (Finset.mem_erase.mp hw).1.symm
    have hden_pos := C.one_sub_min_kernel_pos (v := e.val.2) hne
    have hden_le : 1 - min (C.kernel e.val.2 e.val.1) (C.kernel e.val.2 w) ≤ 1 := by
      linarith [le_min (C.kernel_nonneg e.val.2 e.val.1) (C.kernel_nonneg e.val.2 w)]
    exact (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right (C.kernel_nonneg _ _) hden_le)
  linarith

/-- **Exact Hashimoto reduction:** When all `d ≥ 2` positive outgoing transitions at
`v = e₁.val.2` have equal probability `1 / d`, `nonBacktrackingKernel` has zero
backtracking and equals `C.hashimoto e₁ e₂ / (d - 1)`. -/
theorem nonBacktrackingKernel_eq_hashimoto_div {d : ℕ} (hd : 2 ≤ d)
    (e₁ e₂ : C.PositiveEdge)
    (hunif : ∀ w : α, C.kernel e₁.val.2 w = 0 ∨ C.kernel e₁.val.2 w = (d : ℝ)⁻¹) :
    C.nonBacktrackingKernel.step e₁ e₂ = C.hashimoto e₁ e₂ / ((d : ℝ) - 1) := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hku : C.kernel e₁.val.2 e₁.val.1 = (d : ℝ)⁻¹ := by
    have hpos : 0 < C.kernel e₁.val.2 e₁.val.1 := by
      rw [kernel, C.flow_symm]
      exact div_pos e₁.property (C.mass_pos _)
    exact (hunif e₁.val.1).resolve_left hpos.ne'
  by_cases hconn : e₁.val.2 = e₂.val.1
  · by_cases hnb : e₁.val.1 ≠ e₂.val.2
    · have hkw : C.kernel e₁.val.2 e₂.val.2 = (d : ℝ)⁻¹ := by
        have hpos : 0 < C.kernel e₁.val.2 e₂.val.2 := by
          rw [kernel, hconn]
          exact div_pos e₂.property (C.mass_pos _)
        exact (hunif e₂.val.2).resolve_left hpos.ne'
      rw [C.nonBacktrackingKernel_step_of_ne hconn hnb, hashimoto, ite_eq_left ⟨hconn, hnb⟩,
        hku, hkw, min_self]
      field_simp [hd_pos.ne', hd1_pos.ne']
    · push Not at hnb
      have heq : e₂ = C.reverseEdge e₁ := Subtype.ext (Prod.ext hconn.symm hnb.symm)
      subst heq
      rw [C.nonBacktrackingKernel_step_reverse, hashimoto, ite_eq_right (by simp [reverseEdge]), zero_div]
      have hterm : ∀ w ∈ Finset.univ.erase e₁.val.1,
          C.nbForward e₁.val.2 e₁.val.1 w = C.kernel e₁.val.2 w / (1 - (d : ℝ)⁻¹) := by
        intro w _
        rcases hunif w with hw0 | hwd
        · simp [nbForward, hw0]
        · simp [nbForward, hku, hwd]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      have hsum_compl : ∑ w ∈ Finset.univ.erase e₁.val.1, C.kernel e₁.val.2 w = 1 - (d : ℝ)⁻¹ := by
        have hsplit := Finset.sum_erase_add (s := Finset.univ) (C.kernel e₁.val.2) (Finset.mem_univ e₁.val.1)
        rw [C.kernel_sum e₁.val.2, hku] at hsplit
        linarith
      have h1md_pos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
        have : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < d by omega))
        linarith
      rw [hsum_compl, div_self h1md_pos.ne', sub_self]
  · rw [C.nonBacktrackingKernel_step_of_not_conn hconn, hashimoto, ite_eq_right (by simp [hconn]), zero_div]

/-! ### 2. Lifted class-conditional edge refresh and non-backtracking + refresh -/

/-- Class-conditional edge refresh: from any directed edge `e₁ = (u, v)`, redraw a
directed edge `e₂ = (u', v')` from `C.edgeFlowMass` conditioned on `q v' = q v`. -/
noncomputable def edgeRefreshKernel (q : α → β) (hq : Function.Surjective q) :
    OracleKernel C.PositiveEdge where
  step e₁ e₂ := by
    classical
    exact if q e₁.val.2 = q e₂.val.2 then C.edgeFlowMass e₂ / (C.quotient q hq).mass (q e₁.val.2) else 0
  nonneg e₁ e₂ := by
    classical
    split
    · exact div_nonneg (C.edgeFlowMass_pos e₂).le ((C.quotient q hq).mass_pos _).le
    · exact le_rfl
  row_sum e₁ := by
    classical
    simp only [fun e₂ : C.PositiveEdge => eq_comm (a := q e₁.val.2) (b := q e₂.val.2),
      ← Finset.sum_filter, ← Finset.sum_div]
    change sumFiber (q ∘ C.edgeTarget) C.edgeFlowMass (q e₁.val.2) / (C.quotient q hq).mass (q e₁.val.2) = 1
    rw [C.sum_edgeFlowMass_class q hq (q e₁.val.2)]
    exact div_self ((C.quotient q hq).mass_pos _).ne'

theorem edgeRefreshKernel_detailedBalance (q : α → β) (hq : Function.Surjective q)
    (e₁ e₂ : C.PositiveEdge) :
    C.edgeFlowMass e₁ * (C.edgeRefreshKernel q hq).step e₁ e₂ =
      C.edgeFlowMass e₂ * (C.edgeRefreshKernel q hq).step e₂ e₁ := by
  classical
  by_cases h : q e₁.val.2 = q e₂.val.2
  · simp only [edgeRefreshKernel, h, ite_true]
    ring
  · simp [edgeRefreshKernel, h, Ne.symm h]

theorem edgeRefreshKernel_stationary (q : α → β) (hq : Function.Surjective q) :
    (C.edgeRefreshKernel q hq).IsStationary C.edgeFlowMass := by
  funext e₂
  unfold OracleKernel.push
  calc
    ∑ e₁ : C.PositiveEdge, C.edgeFlowMass e₁ * (C.edgeRefreshKernel q hq).step e₁ e₂
        = ∑ e₁ : C.PositiveEdge, C.edgeFlowMass e₂ * (C.edgeRefreshKernel q hq).step e₂ e₁ :=
          Finset.sum_congr rfl fun e₁ _ => C.edgeRefreshKernel_detailedBalance q hq e₁ e₂
    _ = C.edgeFlowMass e₂ * ∑ e₁ : C.PositiveEdge, (C.edgeRefreshKernel q hq).step e₂ e₁ :=
          (Finset.mul_sum _ _ _).symm
    _ = C.edgeFlowMass e₂ := by rw [(C.edgeRefreshKernel q hq).row_sum, mul_one]

/-- The target-vertex marginal of `edgeRefreshKernel` equals the vertex conditional
refresh kernel `C.refreshKernel q hq`. -/
theorem edgeRefreshKernel_target_marginal (q : α → β) (hq : Function.Surjective q)
    (e₁ : C.PositiveEdge) (v : α) :
    sumFiber C.edgeTarget ((C.edgeRefreshKernel q hq).step e₁) v =
      C.refreshKernel q hq e₁.val.2 v := by
  classical
  rw [sumFiber, Finset.sum_filter]
  by_cases h : q e₁.val.2 = q v
  · rw [refreshKernel, ite_eq_left h]
    have hcongr : ∀ e₂ : C.PositiveEdge,
        (if C.edgeTarget e₂ = v then (C.edgeRefreshKernel q hq).step e₁ e₂ else 0) =
        (if C.edgeTarget e₂ = v then C.edgeFlowMass e₂ else 0) / (C.quotient q hq).mass (q e₁.val.2) := by
      intro e₂
      by_cases hv : C.edgeTarget e₂ = v
      · have hq2 : q e₁.val.2 = q e₂.val.2 := by rw [← hv] at h; exact h
        simp [edgeRefreshKernel, hv, hq2]
      · simp [hv]
    simp_rw [hcongr, ← Finset.sum_div, ← Finset.sum_filter]
    change sumFiber C.edgeTarget C.edgeFlowMass v / (C.quotient q hq).mass (q e₁.val.2) = _
    rw [C.sum_edgeFlowMass_target v]
  · rw [refreshKernel, ite_eq_right h]
    refine Finset.sum_eq_zero fun e₂ _ => ?_
    by_cases hv : C.edgeTarget e₂ = v
    · have hq2 : q e₁.val.2 ≠ q e₂.val.2 := by rw [← hv] at h; exact h
      simp [edgeRefreshKernel, hv, hq2]
    · simp [hv]

/-- Non-backtracking local steps mixed with class-conditional edge refresh at rate `r`. -/
noncomputable def nonBacktrackingRefreshKernel (q : α → β) (hq : Function.Surjective q)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) : OracleKernel C.PositiveEdge :=
  C.nonBacktrackingKernel.mix (C.edgeRefreshKernel q hq) r hr hr₁

theorem nonBacktrackingRefreshKernel_stationary (q : α → β) (hq : Function.Surjective q)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (C.nonBacktrackingRefreshKernel q hq r hr hr₁).IsStationary C.edgeFlowMass :=
  (C.nonBacktrackingKernel_stationary).mix (C.edgeRefreshKernel_stationary q hq) hr hr₁

/-- Relative entropy against the edge-flow stationary law (`C.edgeLift`) never increases
under `nonBacktrackingRefreshKernel`. -/
theorem nonBacktrackingRefreshKernel_densityEntropy_le (q : α → β) (hq : Function.Surjective q)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (f : C.PositiveEdge → ℝ) (hf : ∀ e, 0 ≤ f e) :
    C.edgeLift.densityEntropy
        ((C.nonBacktrackingRefreshKernel q hq r hr hr₁).densityStep C.edgeLift f) ≤
      C.edgeLift.densityEntropy f :=
  (C.nonBacktrackingRefreshKernel q hq r hr hr₁).densityEntropy_step_le C.edgeLift
    (C.edgeFlowMass_eq_edgeLift_mass ▸ C.nonBacktrackingRefreshKernel_stationary q hq r hr hr₁) f hf

/-- **Exact two-step class-exit recovery (syntactic renormalization):**
Starting from *any* directed edge `e₁ = (u, v)`, two steps of
`nonBacktrackingRefreshKernel` transition to any target class `c` with probability
at least `r * (1 - r)` times the quotient transition probability
`(C.quotient q hq).kernel (q v) c`, independently of the current representative `v`
and independently of the fiber size / degeneracy. -/
theorem nonBacktrackingRefreshKernel_twoStep_class_ge (q : α → β) (hq : Function.Surjective q)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (e₁ : C.PositiveEdge) (c : β) :
    r * (1 - r) * (C.quotient q hq).kernel (q e₁.val.2) c ≤
      ∑ e₂ : C.PositiveEdge,
        (C.nonBacktrackingRefreshKernel q hq r hr hr₁).step e₁ e₂ *
          sumFiber (q ∘ C.edgeTarget)
            ((C.nonBacktrackingRefreshKernel q hq r hr hr₁).step e₂) c := by
  classical
  let D := C.nonBacktrackingRefreshKernel q hq r hr hr₁
  let b := q e₁.val.2
  have hr' : 0 ≤ 1 - r := sub_nonneg.mpr hr₁
  have hterm_nonneg (e₂ : C.PositiveEdge) :
      0 ≤ D.step e₁ e₂ * sumFiber (q ∘ C.edgeTarget) (D.step e₂) c :=
    mul_nonneg (D.nonneg e₁ e₂) (Finset.sum_nonneg fun e₃ _ => D.nonneg e₂ e₃)
  have hsub : sumFiber (q ∘ C.edgeTarget)
      (fun e₂ => D.step e₁ e₂ * sumFiber (q ∘ C.edgeTarget) (D.step e₂) c) b ≤
      ∑ e₂, D.step e₁ e₂ * sumFiber (q ∘ C.edgeTarget) (D.step e₂) c := by
    unfold sumFiber
    exact Finset.sum_le_univ_sum_of_nonneg hterm_nonneg
  refine le_trans ?_ hsub
  have hlow (e₂ : C.PositiveEdge) (he₂ : q e₂.val.2 = b) :
      r * (1 - r) * (C.edgeFlowMass e₂ / (C.quotient q hq).mass b *
        sumFiber (q ∘ C.edgeTarget) (C.nonBacktrackingKernel.step e₂) c) ≤
        D.step e₁ e₂ * sumFiber (q ∘ C.edgeTarget) (D.step e₂) c := by
    have h1 : r * (C.edgeFlowMass e₂ / (C.quotient q hq).mass b) ≤ D.step e₁ e₂ := by
      change r * (C.edgeFlowMass e₂ / (C.quotient q hq).mass b) ≤
        (1 - r) * C.nonBacktrackingKernel.step e₁ e₂ + r * (C.edgeRefreshKernel q hq).step e₁ e₂
      have href : (C.edgeRefreshKernel q hq).step e₁ e₂ =
          C.edgeFlowMass e₂ / (C.quotient q hq).mass b := by
        simp [edgeRefreshKernel, b, he₂.symm]
      rw [href]
      exact le_add_of_nonneg_left (mul_nonneg hr' (C.nonBacktrackingKernel.nonneg e₁ e₂))
    have h2 : (1 - r) * sumFiber (q ∘ C.edgeTarget) (C.nonBacktrackingKernel.step e₂) c ≤
        sumFiber (q ∘ C.edgeTarget) (D.step e₂) c := by
      unfold sumFiber
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e₃ _ => ?_
      change (1 - r) * C.nonBacktrackingKernel.step e₂ e₃ ≤
        (1 - r) * C.nonBacktrackingKernel.step e₂ e₃ + r * (C.edgeRefreshKernel q hq).step e₂ e₃
      exact le_add_of_nonneg_right (mul_nonneg hr ((C.edgeRefreshKernel q hq).nonneg e₂ e₃))
    calc
      r * (1 - r) * (C.edgeFlowMass e₂ / (C.quotient q hq).mass b *
          sumFiber (q ∘ C.edgeTarget) (C.nonBacktrackingKernel.step e₂) c)
          = (r * (C.edgeFlowMass e₂ / (C.quotient q hq).mass b)) *
            ((1 - r) * sumFiber (q ∘ C.edgeTarget) (C.nonBacktrackingKernel.step e₂) c) := by ring
      _ ≤ D.step e₁ e₂ * sumFiber (q ∘ C.edgeTarget) (D.step e₂) c :=
        mul_le_mul h1 h2
          (mul_nonneg hr' (Finset.sum_nonneg fun e₃ _ => C.nonBacktrackingKernel.nonneg e₂ e₃))
          (D.nonneg e₁ e₂)
  -- Exact stationary flow identity: summing `π(e₂) * NB(e₂, e₃)` over `e₂` ending in `b`
  -- and `e₃` ending in `c` equals the exact quotient flow `(C.quotient q hq).flow b c`.
  have hflow_id :
      sumFiber (q ∘ C.edgeTarget)
        (fun e₂ => C.edgeFlowMass e₂ *
          sumFiber (q ∘ C.edgeTarget) (C.nonBacktrackingKernel.step e₂) c) b =
        (C.quotient q hq).flow b c := by
    have hinner : ∀ e₃ : C.PositiveEdge,
        sumFiber (q ∘ C.edgeTarget)
          (fun e₂ => C.edgeFlowMass e₂ * C.nonBacktrackingKernel.step e₂ e₃) b =
          if q e₃.val.1 = b then C.edgeFlowMass e₃ else 0 := by
      intro e₃
      by_cases hsrc : q e₃.val.1 = b
      · rw [ite_eq_left hsrc]
        have hstat := congrFun C.nonBacktrackingKernel_stationary e₃
        unfold OracleKernel.push at hstat
        rw [← hstat, sumFiber, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        by_cases hconn : e₂.val.2 = e₃.val.1
        · have hb2 : q e₂.val.2 = b := by rw [hconn, hsrc]
          simp [edgeTarget, hb2]
        · rw [C.nonBacktrackingKernel_step_of_not_conn hconn, mul_zero, ite_self]
      · rw [ite_eq_right hsrc, sumFiber]
        refine Finset.sum_eq_zero fun e₂ he₂ => ?_
        have hb2 : q e₂.val.2 = b := (Finset.mem_filter.mp he₂).2
        have hconn : e₂.val.2 ≠ e₃.val.1 := fun h => hsrc (by rw [← h, hb2])
        rw [C.nonBacktrackingKernel_step_of_not_conn hconn, mul_zero]
    calc
      sumFiber (q ∘ C.edgeTarget)
          (fun e₂ => C.edgeFlowMass e₂ *
            sumFiber (q ∘ C.edgeTarget) (C.nonBacktrackingKernel.step e₂) c) b
          = ∑ e₂ ∈ Finset.univ.filter (fun e => q e.val.2 = b),
              ∑ e₃ ∈ Finset.univ.filter (fun e => q e.val.2 = c),
                C.edgeFlowMass e₂ * C.nonBacktrackingKernel.step e₂ e₃ := by
            unfold sumFiber
            refine Finset.sum_congr rfl fun e₂ _ => Finset.mul_sum _ _ _
      _ = ∑ e₃ ∈ Finset.univ.filter (fun e => q e.val.2 = c),
            ∑ e₂ ∈ Finset.univ.filter (fun e => q e.val.2 = b),
              C.edgeFlowMass e₂ * C.nonBacktrackingKernel.step e₂ e₃ := Finset.sum_comm
      _ = ∑ e₃ ∈ Finset.univ.filter (fun e => q e.val.2 = c),
            if q e₃.val.1 = b then C.edgeFlowMass e₃ else 0 :=
          Finset.sum_congr rfl fun e₃ _ => hinner e₃
      _ = ∑ e₃ : C.PositiveEdge,
            if q e₃.val.1 = b ∧ q e₃.val.2 = c then C.flow e₃.val.1 e₃.val.2 else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e₃ _ => ?_
          by_cases h1 : q e₃.val.1 = b <;> by_cases h2 : q e₃.val.2 = c <;> simp [h1, h2, edgeFlowMass]
      _ = ∑ p : α × α, if q p.1 = b ∧ q p.2 = c then C.flow p.1 p.2 else 0 :=
          C.sum_pos_flow_support' (fun p => if q p.1 = b ∧ q p.2 = c then C.flow p.1 p.2 else 0)
            (by intro p hp; simp [hp])
      _ = (C.quotient q hq).flow b c := by
          rw [Fintype.sum_prod_type]
          change _ = ∑ x ∈ Finset.univ.filter (fun x => q x = b),
            ∑ y ∈ Finset.univ.filter (fun y => q y = c), C.flow x y
          simp_rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : q x = b <;> simp [hx]
  have hsum_eq :
      sumFiber (q ∘ C.edgeTarget)
        (fun e₂ => r * (1 - r) * (C.edgeFlowMass e₂ / (C.quotient q hq).mass b *
          sumFiber (q ∘ C.edgeTarget) (C.nonBacktrackingKernel.step e₂) c)) b =
        r * (1 - r) * (C.quotient q hq).kernel b c := by
    have hrew :
        sumFiber (q ∘ C.edgeTarget)
          (fun e₂ => r * (1 - r) * (C.edgeFlowMass e₂ / (C.quotient q hq).mass b *
            sumFiber (q ∘ C.edgeTarget) (C.nonBacktrackingKernel.step e₂) c)) b =
        r * (1 - r) * (sumFiber (q ∘ C.edgeTarget)
          (fun e₂ => C.edgeFlowMass e₂ *
            sumFiber (q ∘ C.edgeTarget) (C.nonBacktrackingKernel.step e₂) c) b /
          (C.quotient q hq).mass b) := by
      unfold sumFiber
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ => by ring
    rw [hrew, hflow_id, kernel]
  rw [← hsum_eq]
  unfold sumFiber
  refine Finset.sum_le_sum fun e₂ he₂ => hlow e₂ (Finset.mem_filter.mp he₂).2

/-- For any class-dependent loss `ℓ : β → ℝ`, the class-conditional vertex refresh law
of `C.tilt (ℓ ∘ q)` is identical to the prior conditional refresh law `C.refreshKernel q hq`. -/
theorem tilt_refreshKernel_eq (q : α → β) (hq : Function.Surjective q) (loss : β → ℝ) :
    (C.tilt (loss ∘ q)).refreshKernel q hq = C.refreshKernel q hq := by
  classical
  funext x y
  by_cases hxy : q x = q y
  · simp only [refreshKernel, hxy, ite_true, C.quotient_tilt q hq loss]
    change (C.mass y * Real.exp (-loss (q y)) / C.mean (fun z => Real.exp (-loss (q z)))) /
        ((C.quotient q hq).mass (q y) * Real.exp (-loss (q y)) /
          (C.quotient q hq).mean (fun b => Real.exp (-loss b))) =
      C.mass y / (C.quotient q hq).mass (q y)
    have hmean : C.mean (fun z => Real.exp (-loss (q z))) =
        (C.quotient q hq).mean (fun b => Real.exp (-loss b)) :=
      (C.quotient_mean q hq (fun b => Real.exp (-loss b))).symm
    rw [hmean]
    have hexp : Real.exp (-loss (q y)) ≠ 0 := (Real.exp_pos _).ne'
    have hZ : (C.quotient q hq).mean (fun b => Real.exp (-loss b)) ≠ 0 :=
      ((C.quotient q hq).mean_pos _ (fun _ => Real.exp_pos _)).ne'
    have hqm : (C.quotient q hq).mass (q y) ≠ 0 := ((C.quotient q hq).mass_pos _).ne'
    field_simp [hexp, hZ, hqm]
  · simp [refreshKernel, hxy]

/-- Applying `nonBacktrackingRefreshKernel` to a class-tilted chain `C.tilt (loss ∘ q)`
preserves the exact tilted edge-flow law, whose vertex marginal is the tilted posterior
`(C.tilt (loss ∘ q)).mass` and whose class marginal is `((C.quotient q hq).tilt loss).mass`. -/
theorem tilt_nonBacktrackingRefreshKernel_stationary (q : α → β) (hq : Function.Surjective q)
    (loss : β → ℝ) (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    let T := C.tilt (loss ∘ q)
    (T.nonBacktrackingRefreshKernel q hq r hr hr₁).IsStationary T.edgeFlowMass ∧
      (∀ x : α, sumFiber T.edgeTarget T.edgeFlowMass x = T.mass x) ∧
      (∀ b : β, sumFiber (q ∘ T.edgeTarget) T.edgeFlowMass b = ((C.quotient q hq).tilt loss).mass b) := by
  intro T
  refine ⟨T.nonBacktrackingRefreshKernel_stationary q hq r hr hr₁,
    fun x => T.sum_edgeFlowMass_target x, fun b => ?_⟩
  rw [T.sum_edgeFlowMass_class q hq b, C.quotient_tilt q hq loss]

end NonBacktracking

/-! ### 3. Quantitative `O(n)` vs. `Θ(n^2)` speedup on the `2n`-cycle -/

section CycleSeparation

private theorem zmod_add_one_ne_self {N : ℕ} (hN : 3 ≤ N) (x : ZMod N) : x + 1 ≠ x := by
  intro h
  have h1 : (1 : ZMod N) = 0 := by
    have := sub_eq_zero.mpr h
    simpa using this
  have hdiv : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1)
  have hle : N ≤ 1 := Nat.le_of_dvd Nat.one_pos hdiv
  omega

private theorem zmod_add_one_ne_sub_one {N : ℕ} (hN : 3 ≤ N) (x : ZMod N) : x + 1 ≠ x - 1 := by
  intro h
  have h2 : (2 : ZMod N) = 0 := by
    have := sub_eq_zero.mpr h
    have heq : x + 1 - (x - 1) = (2 : ZMod N) := by ring
    rwa [heq] at this
  have hdiv : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h2)
  have hle : N ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  omega

/-- The symmetric nearest-neighbor reversible random walk on the `N`-cycle `ZMod N` (`3 ≤ N`). -/
noncomputable def cycleChain (N : ℕ) [NeZero N] (hN : 3 ≤ N) : ReversibleChain (ZMod N) where
  mass := fun _ => (N : ℝ)⁻¹
  flow := fun x y => if y = x + 1 ∨ y = x - 1 then (2 * (N : ℝ))⁻¹ else 0
  mass_pos := fun _ => inv_pos.mpr (by exact_mod_cast (show 0 < N by omega))
  mass_sum := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (show N ≠ 0 by omega))
  flow_nonneg := fun x y => by
    split_ifs
    · positivity
    · exact le_rfl
  flow_symm := fun x y => by
    have hiff : (y = x + 1 ∨ y = x - 1) ↔ (x = y + 1 ∨ x = y - 1) := by
      constructor <;> rintro (h | h)
      · right; rw [h]; ring
      · left; rw [h]; ring
      · right; rw [h]; ring
      · left; rw [h]; ring
    simp only [hiff]
  flow_sum := fun x => by
    have hne : x + 1 ≠ x - 1 := zmod_add_one_ne_sub_one hN x
    have hrew : (∑ y : ZMod N, if y = x + 1 ∨ y = x - 1 then (2 * (N : ℝ))⁻¹ else 0) =
        ∑ y ∈ ({x + 1, x - 1} : Finset (ZMod N)), (2 * (N : ℝ))⁻¹ := by
      rw [← Finset.sum_filter]
      congr 1
      ext y
      simp
    rw [hrew, Finset.sum_pair hne]
    have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp [hNpos]
    ring

theorem cycleChain_mass (N : ℕ) [NeZero N] (hN : 3 ≤ N) (x : ZMod N) :
    (cycleChain N hN).mass x = (N : ℝ)⁻¹ := rfl

theorem cycleChain_kernel (N : ℕ) [NeZero N] (hN : 3 ≤ N) (x y : ZMod N) :
    (cycleChain N hN).kernel x y = if y = x + 1 ∨ y = x - 1 then 1 / 2 else 0 := by
  have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [kernel, cycleChain]
  split_ifs
  · field_simp [hNpos]
  · simp

/-- Forward directed edge `(x, x + 1)` on the `N`-cycle. -/
def cycleFwdEdge (N : ℕ) [NeZero N] (hN : 3 ≤ N) (x : ZMod N) : (cycleChain N hN).PositiveEdge :=
  ⟨(x, x + 1), by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    simp only [cycleChain, true_or, ite_true]
    positivity⟩

/-- Backward directed edge `(x, x - 1)` on the `N`-cycle. -/
def cycleBwdEdge (N : ℕ) [NeZero N] (hN : 3 ≤ N) (x : ZMod N) : (cycleChain N hN).PositiveEdge :=
  ⟨(x, x - 1), by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    simp only [cycleChain, or_true, ite_true]
    positivity⟩

/-- On the `N`-cycle, `nonBacktrackingKernel` moves deterministically forward along
`(x, x + 1) → (x + 1, x + 2)` with probability `1` (exact Hashimoto operator, zero backtracking). -/
theorem cycleChain_nonBacktracking_fwd (N : ℕ) [NeZero N] (hN : 3 ≤ N) (x : ZMod N)
    (e₂ : (cycleChain N hN).PositiveEdge) :
    (cycleChain N hN).nonBacktrackingKernel.step (cycleFwdEdge N hN x) e₂ =
      if e₂ = cycleFwdEdge N hN (x + 1) then 1 else 0 := by
  have hunif : ∀ w : ZMod N,
      (cycleChain N hN).kernel (cycleFwdEdge N hN x).val.2 w = 0 ∨
      (cycleChain N hN).kernel (cycleFwdEdge N hN x).val.2 w = ((2 : ℕ) : ℝ)⁻¹ := by
    intro w
    rw [cycleChain_kernel]
    split_ifs <;> norm_num
  rw [(cycleChain N hN).nonBacktrackingKernel_eq_hashimoto_div (d := 2) le_rfl _ _ hunif]
  norm_num [hashimoto]
  by_cases heq : e₂ = cycleFwdEdge N hN (x + 1)
  · subst heq
    have hne : x ≠ x + 1 + 1 := by
      intro h
      have h2 : (2 : ZMod N) = 0 := by
        have := sub_eq_zero.mpr h.symm
        have heq' : x + 1 + 1 - x = (2 : ZMod N) := by ring
        rwa [heq'] at this
      have hdiv : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h2)
      have hle : N ≤ 2 := Nat.le_of_dvd (by decide) hdiv
      omega
    simp [cycleFwdEdge, hne]
  · rw [ite_eq_right heq, ite_eq_right]
    rintro ⟨h1, h2⟩
    apply heq
    have hmem : e₂.val.2 = e₂.val.1 + 1 ∨ e₂.val.2 = e₂.val.1 - 1 := by
      have hp := e₂.property
      simp only [cycleChain] at hp
      by_contra h
      simp [h] at hp
    rcases hmem with hf | hb
    · exact Subtype.ext (Prod.ext h1.symm (by rw [hf, ← h1]; rfl))
    · exfalso
      apply h2
      rw [hb, ← h1]
      change x = x + 1 - 1
      ring

/-- Any hitting-time solution of the reversible `2n`-cycle at target `{0}` equals `n^2`
at the antipodal midpoint `n : ZMod (2 * n)`. -/
theorem cycleChain_midpoint_reversible_hitting {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n)
    {h : ZMod (2 * n) → ℝ}
    (hsol : (cycleChain (2 * n) (by omega)).IsHittingSolution ({0} : Set (ZMod (2 * n))) h) :
    h (n : ZMod (2 * n)) = (n : ℝ) ^ 2 := by
  let g (k : ℕ) : ℝ := h (k : ZMod (2 * n))
  have hsym : OracleSchedule.IsSymmetricCycleHitting (2 * n) g := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [g] using hsol.1 0 (Set.mem_singleton 0)
    · change h ((2 * n : ℕ) : ZMod (2 * n)) = 0
      rw [ZMod.natCast_self]
      exact hsol.1 0 (Set.mem_singleton 0)
    · intro i hi
      have hne0 : ((i + 1 : ℕ) : ZMod (2 * n)) ≠ 0 := by
        intro h0
        have hdiv : (2 * n) ∣ (i + 1) := (ZMod.natCast_eq_zero_iff (i + 1) (2 * n)).mp h0
        have hle : 2 * n ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hdiv
        omega
      have heq := hsol.2 ((i + 1 : ℕ) : ZMod (2 * n)) (by simpa using hne0)
      have hsum : (∑ y : ZMod (2 * n),
          (cycleChain (2 * n) (by omega)).kernel ((i + 1 : ℕ) : ZMod (2 * n)) y * h y) =
          (g i + g (i + 2)) / 2 := by
        have hne : ((i + 1 : ℕ) : ZMod (2 * n)) + 1 ≠ ((i + 1 : ℕ) : ZMod (2 * n)) - 1 :=
          zmod_add_one_ne_sub_one (by omega) _
        have hrew : (∑ y : ZMod (2 * n),
            (cycleChain (2 * n) (by omega)).kernel ((i + 1 : ℕ) : ZMod (2 * n)) y * h y) =
            ∑ y ∈ ({((i + 1 : ℕ) : ZMod (2 * n)) + 1,
              ((i + 1 : ℕ) : ZMod (2 * n)) - 1} : Finset (ZMod (2 * n))), (1 / 2 : ℝ) * h y := by
          simp_rw [cycleChain_kernel, ite_mul, zero_mul, ← Finset.sum_filter]
          congr 1
          ext y
          simp
        rw [hrew, Finset.sum_pair hne]
        have hplus : ((i + 1 : ℕ) : ZMod (2 * n)) + 1 = ((i + 2 : ℕ) : ZMod (2 * n)) := by
          push_cast; ring
        have hminus : ((i + 1 : ℕ) : ZMod (2 * n)) - 1 = (i : ZMod (2 * n)) := by
          push_cast; ring
        rw [hplus, hminus]
        change (1 / 2 : ℝ) * g (i + 2) + (1 / 2 : ℝ) * g i = (g i + g (i + 2)) / 2
        ring
      change h ((i + 1 : ℕ) : ZMod (2 * n)) = 1 + (g i + g (i + 2)) / 2
      rw [heq, hsum]
  have hval := OracleSchedule.symmetricCycle_hitting_eq (N := 2 * n) (by omega) hsym (i := n) (by omega)
  change g n = (n : ℝ) ^ 2
  rw [hval]
  push_cast
  ring

/-- On the `2n`-cycle, the lifted non-backtracking walk starting from the forward edge
`(n - 1, n)` arriving at the midpoint `n` deterministically hits the lifted target
`{e | e.val.2 = 0}` in exact time `n`: survival is `0` at step `n` and `1` for `t < n`. -/
theorem cycleChain_midpoint_nonBacktracking_survival {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n) :
    let C := cycleChain (2 * n) (by omega)
    let target : Finset C.PositiveEdge :=
      open Classical in Finset.univ.filter fun e => e.val.2 = 0
    (open Classical in C.nonBacktrackingKernel.survival target n
      (cycleFwdEdge (2 * n) (by omega) ((n : ZMod (2 * n)) - 1))) = 0 ∧
    (∀ t < n, (open Classical in C.nonBacktrackingKernel.survival target t
      (cycleFwdEdge (2 * n) (by omega) ((n : ZMod (2 * n)) - 1))) = 1) := by
  classical
  have hN : 3 ≤ 2 * n := by omega
  let C := cycleChain (2 * n) hN
  let target : Finset C.PositiveEdge := Finset.univ.filter fun e => e.val.2 = 0
  have hstep_surv : ∀ (t : ℕ) (x : ZMod (2 * n)), x + 1 ≠ 0 →
      C.nonBacktrackingKernel.survival target (t + 1) (cycleFwdEdge (2 * n) hN x) =
        C.nonBacktrackingKernel.survival target t (cycleFwdEdge (2 * n) hN (x + 1)) := by
    intro t x hx
    have hnot : cycleFwdEdge (2 * n) hN x ∉ target := by
      simp [target, cycleFwdEdge, hx]
    rw [OracleKernel.survival, ite_eq_right hnot]
    by_cases hnext : cycleFwdEdge (2 * n) hN (x + 1) ∈ target
    · rw [C.nonBacktrackingKernel.survival_eq_zero target hnext]
      refine Finset.sum_eq_zero fun e₂ he₂ => ?_
      have hne : e₂ ≠ cycleFwdEdge (2 * n) hN (x + 1) :=
        fun h => (Finset.mem_compl.mp he₂) (h ▸ hnext)
      rw [cycleChain_nonBacktracking_fwd (2 * n) hN x e₂, ite_eq_right hne, zero_mul]
    · rw [Finset.sum_eq_single (cycleFwdEdge (2 * n) hN (x + 1))]
      · rw [cycleChain_nonBacktracking_fwd (2 * n) hN x, ite_eq_left rfl, one_mul]
      · intro e₂ _ hne
        rw [cycleChain_nonBacktracking_fwd (2 * n) hN x e₂, ite_eq_right hne, zero_mul]
      · intro hnotmem
        exact (hnotmem (Finset.mem_compl.mpr hnext)).elim
  have hshift : ∀ (k : ℕ) (t : ℕ) (m : ℕ), 0 < m → m + k ≤ 2 * n →
      C.nonBacktrackingKernel.survival target (t + k)
        (cycleFwdEdge (2 * n) hN ((m : ZMod (2 * n)) - 1)) =
      C.nonBacktrackingKernel.survival target t
        (cycleFwdEdge (2 * n) hN (((m + k : ℕ) : ZMod (2 * n)) - 1)) := by
    intro k
    induction k with
    | zero => intro t m _ _; simp
    | succ k ih =>
      intro t m hm hle
      have hne0 : ((m : ZMod (2 * n)) - 1) + 1 ≠ 0 := by
        have heq : ((m : ZMod (2 * n)) - 1) + 1 = (m : ZMod (2 * n)) := by ring
        rw [heq]
        intro h0
        have hdiv : 2 * n ∣ m := (ZMod.natCast_eq_zero_iff m (2 * n)).mp h0
        have hm_ge : 2 * n ≤ m := Nat.le_of_dvd hm hdiv
        omega
      rw [show t + (k + 1) = (t + k) + 1 by omega, hstep_surv (t + k) _ hne0]
      have hnext_eq : ((m : ZMod (2 * n)) - 1) + 1 = (((m + 1 : ℕ) : ZMod (2 * n)) - 1) := by
        push_cast; ring
      rw [hnext_eq, ih t (m + 1) (by omega) (by omega)]
      have hmk : (((m + 1 + k : ℕ) : ZMod (2 * n)) - 1) = (((m + (k + 1) : ℕ) : ZMod (2 * n)) - 1) := by
        push_cast; ring
      rw [hmk]
  constructor
  · have h := hshift n 0 n (by omega) (by omega)
    rw [zero_add] at h
    rw [h]
    have hmem : cycleFwdEdge (2 * n) hN (((n + n : ℕ) : ZMod (2 * n)) - 1) ∈ target := by
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and, cycleFwdEdge]
      have heq : (((n + n : ℕ) : ZMod (2 * n)) - 1) + 1 = ((2 * n : ℕ) : ZMod (2 * n)) := by
        rw [show n + n = 2 * n by omega]; ring
      rw [heq, ZMod.natCast_self]
    exact C.nonBacktrackingKernel.survival_eq_zero target hmem 0
  · intro t ht
    have h := hshift t 0 n (by omega) (by omega)
    rw [zero_add] at h
    rw [h]
    have hnot : cycleFwdEdge (2 * n) hN (((n + t : ℕ) : ZMod (2 * n)) - 1) ∉ target := by
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and, cycleFwdEdge]
      have heq : (((n + t : ℕ) : ZMod (2 * n)) - 1) + 1 = ((n + t : ℕ) : ZMod (2 * n)) := by ring
      rw [heq]
      intro h0
      have hdiv : 2 * n ∣ (n + t) := (ZMod.natCast_eq_zero_iff (n + t) (2 * n)).mp h0
      have hge : 2 * n ≤ n + t := Nat.le_of_dvd (by omega) hdiv
      omega
    rw [OracleKernel.survival, ite_eq_right hnot]

/-- Any hitting-time solution of the lifted non-backtracking walk on the `2n`-cycle
at `{e | e.val.2 = 0}` equals `n` at the midpoint edge `(n - 1, n)`. -/
theorem cycleChain_midpoint_nonBacktracking_hitting {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n)
    {h : (cycleChain (2 * n) (by omega)).PositiveEdge → ℝ}
    (hsol : (cycleChain (2 * n) (by omega)).nonBacktrackingKernel.IsHittingSolution
      {e | e.val.2 = 0} h) :
    h (cycleFwdEdge (2 * n) (by omega) ((n : ZMod (2 * n)) - 1)) = (n : ℝ) := by
  have hN : 3 ≤ 2 * n := by omega
  let C := cycleChain (2 * n) hN
  have hstep : ∀ (k : ℕ) (m : ℕ), 0 < m → m + k ≤ 2 * n →
      h (cycleFwdEdge (2 * n) hN ((m : ZMod (2 * n)) - 1)) =
        (k : ℝ) + h (cycleFwdEdge (2 * n) hN (((m + k : ℕ) : ZMod (2 * n)) - 1)) := by
    intro k
    induction k with
    | zero => intro m _ _; simp
    | succ k ih =>
      intro m hm hle
      have hnot : cycleFwdEdge (2 * n) hN ((m : ZMod (2 * n)) - 1) ∉
          ({e : C.PositiveEdge | e.val.2 = 0} : Set C.PositiveEdge) := by
        intro hmem
        have h0 : (m : ZMod (2 * n)) = 0 := by
          have hval : ((m : ZMod (2 * n)) - 1) + 1 = 0 := hmem
          have heq : ((m : ZMod (2 * n)) - 1) + 1 = (m : ZMod (2 * n)) := by ring
          exact heq.symm.trans hval
        have hdiv : 2 * n ∣ m := (ZMod.natCast_eq_zero_iff m (2 * n)).mp h0
        have hge : 2 * n ≤ m := Nat.le_of_dvd hm hdiv
        omega
      rw [hsol.2 _ hnot]
      have hsum : (∑ y : C.PositiveEdge,
          C.nonBacktrackingKernel.step (cycleFwdEdge (2 * n) hN ((m : ZMod (2 * n)) - 1)) y * h y) =
          h (cycleFwdEdge (2 * n) hN (((m + 1 : ℕ) : ZMod (2 * n)) - 1)) := by
        have hnext_eq : ((m : ZMod (2 * n)) - 1) + 1 = (((m + 1 : ℕ) : ZMod (2 * n)) - 1) := by
          push_cast; ring
        rw [Finset.sum_eq_single (cycleFwdEdge (2 * n) hN (((m : ZMod (2 * n)) - 1) + 1))]
        · rw [cycleChain_nonBacktracking_fwd, ite_eq_left rfl, one_mul, hnext_eq]
        · intro y _ hne
          rw [cycleChain_nonBacktracking_fwd, ite_eq_right hne, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hsum, ih (m + 1) (by omega) (by omega)]
      have hadd : (((m + 1 + k : ℕ) : ZMod (2 * n)) - 1) = (((m + (k + 1) : ℕ) : ZMod (2 * n)) - 1) := by
        push_cast; ring
      rw [hadd]
      push_cast
      ring
  have h0 : h (cycleFwdEdge (2 * n) hN (((n + n : ℕ) : ZMod (2 * n)) - 1)) = 0 := by
    apply hsol.1
    change (((n + n : ℕ) : ZMod (2 * n)) - 1) + 1 = 0
    have heq : (((n + n : ℕ) : ZMod (2 * n)) - 1) + 1 = ((2 * n : ℕ) : ZMod (2 * n)) := by
      rw [show n + n = 2 * n by omega]; ring
    rw [heq, ZMod.natCast_self]
  rw [hstep n n (by omega) (by omega), h0, add_zero]

/-- **Quantitative `O(n)` vs. `Θ(n^2)` non-backtracking speedup on the `2n`-cycle:**
The lifted non-backtracking walk on `cycleChain (2 * n)` (`2 ≤ n`) preserves the
exact same uniform vertex stationary distribution `(2 * n)⁻¹` as the reversible
walk, while reducing the midpoint-to-origin hitting time from `n^2` to `n`. -/
theorem cycleChain_midpoint_separation {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n)
    {hRev : ZMod (2 * n) → ℝ}
    {hNB : (cycleChain (2 * n) (by omega)).PositiveEdge → ℝ}
    (hRevSol : (cycleChain (2 * n) (by omega)).IsHittingSolution ({0} : Set (ZMod (2 * n))) hRev)
    (hNBSol : (cycleChain (2 * n) (by omega)).nonBacktrackingKernel.IsHittingSolution
      {e | e.val.2 = 0} hNB) :
    let C := cycleChain (2 * n) (by omega)
    C.nonBacktrackingKernel.IsStationary C.edgeFlowMass ∧
    (∀ x : ZMod (2 * n), sumFiber C.edgeTarget C.edgeFlowMass x = C.mass x) ∧
    hNB (cycleFwdEdge (2 * n) (by omega) ((n : ZMod (2 * n)) - 1)) = (n : ℝ) ∧
    hRev (n : ZMod (2 * n)) = (n : ℝ) ^ 2 :=
  ⟨(cycleChain (2 * n) (by omega)).nonBacktrackingKernel_stationary,
   fun x => (cycleChain (2 * n) (by omega)).sum_edgeFlowMass_target x,
   cycleChain_midpoint_nonBacktracking_hitting hn hNBSol,
   cycleChain_midpoint_reversible_hitting hn hRevSol⟩

end CycleSeparation

end Hstar.ReversibleChain
