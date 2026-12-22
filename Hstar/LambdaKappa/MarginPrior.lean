module

public import Hstar.Diffusion.Quadratic.LevinSearch
public import Hstar.LambdaKappa.SharedMachine
import Hstar.LambdaKappa.SharedLevin

/-!
# Concrete margin-mixture prior on closed `LambdaKappa 0` terms (E5)

Constructs an explicit, parameter-free subcritical margin-mixture prior
`lkMarginMix : LambdaKappa 0 → ℝ` by injectively encoding scoped `LambdaKappa`
terms into binary trees `Expr Unit Unit` and pulling back `MarginMixture.ladderMix`:

1. **Injective tree encoding (`lkToExpr`, `lkToExpr_injective`):** Encodes all
   seven `LambdaKappa` constructors with left-spine tags into `Expr Unit Unit`,
   preserving exact structural injectivity at every scope `n`.
2. **Concrete sub-probability prior (`lkMarginMix`):** Proves
   `lkMarginMix_nonneg`, `lkMarginMix_summable`, `lkMarginMix_tsum_le_one`, and
   the explicit lower bound `lkMarginMix_ge` in terms of `lkShell t = (lkToExpr t).leaves - 1`.
3. **Parameter-free shared-step Levin bounds:**
   - `lkMarginMix_sharedDet_levinSearch_le` and
     `lkMarginMix_sharedAngelic_levinSearch_le`: any closed term `t` evaluating
     in `T` deterministic (or angelic) `SharedMachine` steps is discovered in
     cumulative work at most
     `(32 / 3) * (Nat.log 4 (lkShell t) + 3)^2 * 4^(lkShell t) * (T + 1)`
     with exact `H*` soundness and bilinear shared memory `(nodes t + 2) * (T + 1)`.
   - `closedBench_concrete_sharedLevin_bound`: on `closedBench k` (`lkShell = 52 * k + 46`),
     achieves `7 * k + 9` steps, `3 * k + 4` heap cells, and explicit
     parameter-free cumulative Levin work
     `≤ (32 / 3) * (Nat.log 4 (52 * k + 46) + 3)^2 * 4^(52 * k + 46) * (7 * k + 10)`.
-/

@[expose] public section
noncomputable section

namespace Hstar.LambdaKappa.SharedMachine

open Hstar.Diffusion.Quadratic

/-- Shorthand for the free binary magma over `Unit` labels. -/
abbrev UnitTree := Hstar.Diffusion.Quadratic.Expr Unit Unit

/-- Left-leaning spine binary tree with `k + 1` leaves, used as an injective
constructor/index tag in `UnitTree`. -/
def tagTree : ℕ → UnitTree
  | 0 => .const ()
  | k + 1 => .node () (tagTree k) (.const ())

theorem tagTree_leaves (k : ℕ) : (tagTree k).leaves = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tagTree, Hstar.Diffusion.Quadratic.Expr.leaves, ih]

theorem tagTree_injective : Function.Injective tagTree := by
  intro a b h
  have hl := congrArg Hstar.Diffusion.Quadratic.Expr.leaves h
  rw [tagTree_leaves, tagTree_leaves] at hl
  omega

/-- Injective binary-tree encoding of scoped `LambdaKappa` terms into
`UnitTree`. -/
def lkToExpr : {n : ℕ} → LambdaKappa n → UnitTree
  | _, .bot => tagTree 0
  | _, .top => tagTree 1
  | _, .var v => .node () (tagTree 2) (tagTree v.val)
  | _, .lam b => .node () (tagTree 3) (lkToExpr b)
  | _, .kon b => .node () (tagTree 4) (lkToExpr b)
  | _, .app f a => .node () (tagTree 5) (.node () (lkToExpr f) (lkToExpr a))
  | _, .join l r => .node () (tagTree 6) (.node () (lkToExpr l) (lkToExpr r))

theorem lkToExpr_leaves_pos {n : ℕ} (t : LambdaKappa n) : 1 ≤ (lkToExpr t).leaves := by
  cases t <;> simp only [lkToExpr, Hstar.Diffusion.Quadratic.Expr.leaves, tagTree_leaves] <;> omega

private theorem tagTree_ne {a b : ℕ} (h : a ≠ b) : tagTree a ≠ tagTree b :=
  fun heq => h (tagTree_injective heq)

private theorem node_tagTree_ne {a b : ℕ} {x y : UnitTree} (h : a ≠ b) :
    Hstar.Diffusion.Quadratic.Expr.node () (tagTree a) x ≠
      Hstar.Diffusion.Quadratic.Expr.node () (tagTree b) y := by
  intro heq
  simp only [Hstar.Diffusion.Quadratic.Expr.node.injEq, true_and] at heq
  exact tagTree_ne h heq.1

theorem lkToExpr_injective {n : ℕ} : Function.Injective (lkToExpr (n := n)) := by
  intro t₁ t₂ h
  induction t₁ with
  | bot =>
    cases t₂ <;> first | rfl | cases h
  | top =>
    cases t₂ with
    | top => rfl
    | bot => cases h
    | var _ | lam _ | kon _ | app _ _ | join _ _ =>
      exact (node_tagTree_ne (by decide) h).elim
  | var v₁ =>
    cases t₂ with
    | var v₂ =>
      simp only [lkToExpr, Hstar.Diffusion.Quadratic.Expr.node.injEq, true_and] at h
      exact congrArg LambdaKappa.var (Fin.ext (tagTree_injective h))
    | bot => cases h
    | top | lam _ | kon _ | app _ _ | join _ _ =>
      exact (node_tagTree_ne (by decide) h).elim
  | lam b₁ ih =>
    cases t₂ with
    | lam b₂ =>
      simp only [lkToExpr, Hstar.Diffusion.Quadratic.Expr.node.injEq, true_and] at h
      exact congrArg LambdaKappa.lam (ih h)
    | bot => cases h
    | top | var _ | kon _ | app _ _ | join _ _ =>
      exact (node_tagTree_ne (by decide) h).elim
  | kon b₁ ih =>
    cases t₂ with
    | kon b₂ =>
      simp only [lkToExpr, Hstar.Diffusion.Quadratic.Expr.node.injEq, true_and] at h
      exact congrArg LambdaKappa.kon (ih h)
    | bot => cases h
    | top | var _ | lam _ | app _ _ | join _ _ =>
      exact (node_tagTree_ne (by decide) h).elim
  | app f₁ a₁ ihf iha =>
    cases t₂ with
    | app f₂ a₂ =>
      simp only [lkToExpr, Hstar.Diffusion.Quadratic.Expr.node.injEq, true_and] at h
      exact congrArg₂ LambdaKappa.app (ihf h.1) (iha h.2)
    | bot => cases h
    | top | var _ | lam _ | kon _ | join _ _ =>
      exact (node_tagTree_ne (by decide) h).elim
  | join l₁ r₁ ihl ihr =>
    cases t₂ with
    | join l₂ r₂ =>
      simp only [lkToExpr, Hstar.Diffusion.Quadratic.Expr.node.injEq, true_and] at h
      exact congrArg₂ LambdaKappa.join (ihl h.1) (ihr h.2)
    | bot => cases h
    | top | var _ | lam _ | kon _ | app _ _ =>
      exact (node_tagTree_ne (by decide) h).elim

/-- Shell index `(lkToExpr t).leaves - 1` of a closed term `t`. -/
def lkShell (t : LambdaKappa 0) : ℕ :=
  (lkToExpr t).leaves - 1

theorem lkToExpr_mem_unitShell (t : LambdaKappa 0) :
    lkToExpr t ∈ unitShell (lkShell t) := by
  rw [mem_unitShell_iff, lkShell]
  have hpos := lkToExpr_leaves_pos t
  omega

/-- Concrete subcritical margin-mixture prior on closed `LambdaKappa 0` terms,
obtained by pulling back `MarginMixture.ladderMix` along `lkToExpr`. -/
def lkMarginMix (t : LambdaKappa 0) : ℝ :=
  ladderMix (lkToExpr t)

theorem lkMarginMix_nonneg (t : LambdaKappa 0) : 0 ≤ lkMarginMix t :=
  ladderMix_nonneg (lkToExpr t)

theorem lkMarginMix_summable : Summable lkMarginMix :=
  ladderMix_summable.comp_injective lkToExpr_injective

theorem lkMarginMix_tsum_le_one : ∑' t : LambdaKappa 0, lkMarginMix t ≤ 1 := by
  have hle : ∑' t : LambdaKappa 0, ladderMix (lkToExpr t) ≤ ∑' e : UnitTree, ladderMix e :=
    tsum_comp_le_tsum_of_inj ladderMix_summable ladderMix_nonneg lkToExpr_injective
  exact hle.trans ladderMix_tsum_le_one

/-- Explicit lower bound on `lkMarginMix t` in terms of `lkShell t`. -/
theorem lkMarginMix_ge (t : LambdaKappa 0) :
    (3 / (8 * ((Nat.log 4 (lkShell t) + 3 : ℕ) : ℝ) ^ 2)) * (1 / (4 : ℝ) ^ (lkShell t)) ≤
      lkMarginMix t :=
  ladderMix_ge_of_mem_unitShell (lkToExpr_mem_unitShell t)

theorem lkMarginMix_pos (t : LambdaKappa 0) : 0 < lkMarginMix t := by
  have hpos_lb : 0 < (3 / (8 * ((Nat.log 4 (lkShell t) + 3 : ℕ) : ℝ) ^ 2)) *
      (1 / (4 : ℝ) ^ (lkShell t)) := by positivity
  exact lt_of_lt_of_le hpos_lb (lkMarginMix_ge t)

private theorem four_mul_levinWork_lkMarginMix_le (t : LambdaKappa 0) (T : ℕ) :
    4 * levinWork lkMarginMix T t ≤
      (32 / 3 : ℝ) * ((Nat.log 4 (lkShell t) + 3 : ℕ) : ℝ) ^ 2 *
        (4 : ℝ) ^ (lkShell t) * ((T + 1 : ℕ) : ℝ) := by
  have hlb := lkMarginMix_ge t
  have hpos_lb : 0 < (3 / (8 * ((Nat.log 4 (lkShell t) + 3 : ℕ) : ℝ) ^ 2)) *
      (1 / (4 : ℝ) ^ (lkShell t)) := by positivity
  unfold levinWork
  have hinv := inv_anti₀ hpos_lb hlb
  have hcalc :
      4 * (((T + 1 : ℕ) : ℝ) / lkMarginMix t) ≤
        4 * (((T + 1 : ℕ) : ℝ) *
          ((3 / (8 * ((Nat.log 4 (lkShell t) + 3 : ℕ) : ℝ) ^ 2)) *
            (1 / (4 : ℝ) ^ (lkShell t)))⁻¹) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity)) (by norm_num)
  refine hcalc.trans_eq ?_
  have h4pos : (4 : ℝ) ^ (lkShell t) ≠ 0 := (pow_pos (by norm_num) _).ne'
  have hlogpos : ((Nat.log 4 (lkShell t) + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [h4pos, hlogpos]
  ring

/-- **E5 (Parameter-free deterministic shared-step Levin bound):** Under the
concrete margin-mixture prior `lkMarginMix`, every closed `LambdaKappa 0` term
evaluating deterministically to `s'` in `T` shared steps is discovered in
cumulative work at most
`(32 / 3) * (Nat.log 4 (lkShell t) + 3)^2 * 4^(lkShell t) * (T + 1)`, with exact
`H*` denotation preservation and bilinear shared memory `(nodes t + 2) * (T + 1)`. -/
theorem lkMarginMix_sharedDet_levinSearch_le {t : LambdaKappa 0} {T : ℕ} {s' : State}
    (heval : DetSteps T (State.init t) s') :
    ∃ m : ℕ,
      T + 1 ≤ phaseAllowance lkMarginMix m t ∧
      cumulWork lkMarginMix m ≤
        (32 / 3 : ℝ) * ((Nat.log 4 (lkShell t) + 3 : ℕ) : ℝ) ^ 2 *
          (4 : ℝ) ^ (lkShell t) * ((T + 1 : ℕ) : ℝ) ∧
      LambdaKappa.denote Fin.elim0 t = s'.denote (heval.wf (State.wf_init t)) ∧
      s'.sharedSize ≤ (nodes t + 2) * (T + 1) := by
  obtain ⟨m, hall, hwork, hden, hmem⟩ :=
    sharedDet_levinSearch_optimal lkMarginMix_nonneg lkMarginMix_summable
      lkMarginMix_tsum_le_one (lkMarginMix_pos t) heval
  exact ⟨m, hall, hwork.trans (four_mul_levinWork_lkMarginMix_le t T), hden, hmem⟩

/-- **E5 (Parameter-free angelic shared-step Levin bound):** Angelic `join`
analogue of `lkMarginMix_sharedDet_levinSearch_le`. -/
theorem lkMarginMix_sharedAngelic_levinSearch_le {t : LambdaKappa 0} {T : ℕ} {s' : State}
    (heval : AngelicSteps T (State.init t) s') :
    ∃ m : ℕ,
      T + 1 ≤ phaseAllowance lkMarginMix m t ∧
      cumulWork lkMarginMix m ≤
        (32 / 3 : ℝ) * ((Nat.log 4 (lkShell t) + 3 : ℕ) : ℝ) ^ 2 *
          (4 : ℝ) ^ (lkShell t) * ((T + 1 : ℕ) : ℝ) ∧
      s'.denote (heval.wf (State.wf_init t)) ≤ LambdaKappa.denote Fin.elim0 t ∧
      s'.sharedSize ≤ (nodes t + 2) * (T + 1) := by
  obtain ⟨m, hall, hwork, hden, hmem⟩ :=
    sharedAngelic_levinSearch_optimal lkMarginMix_nonneg lkMarginMix_summable
      lkMarginMix_tsum_le_one (lkMarginMix_pos t) heval
  exact ⟨m, hall, hwork.trans (four_mul_levinWork_lkMarginMix_le t T), hden, hmem⟩

/-! ### Exact encoding size and concrete bound on `closedBench k` -/

private theorem lkToExpr_benchPair_leaves (n : ℕ) :
    (lkToExpr (benchPair n)).leaves = 15 := by
  simp [benchPair, lkToExpr, Hstar.Diffusion.Quadratic.Expr.leaves, tagTree_leaves]

private theorem lkToExpr_benchPairShift_leaves (n : ℕ) :
    (lkToExpr (benchPairShift n)).leaves = 17 := by
  have h2 : (2 : ℕ) % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [benchPairShift, lkToExpr, Hstar.Diffusion.Quadratic.Expr.leaves, tagTree_leaves, h2]

theorem lkToExpr_benchSource_leaves (n k : ℕ) :
    (lkToExpr (benchSource n k)).leaves = 52 * k + 23 := by
  induction k generalizing n with
  | zero =>
    simp [benchSource, lkToExpr, Hstar.Diffusion.Quadratic.Expr.leaves, tagTree_leaves]
  | succ k ih =>
    simp only [benchSource, lkToExpr, Hstar.Diffusion.Quadratic.Expr.leaves, tagTree_leaves,
      lkToExpr_benchPair_leaves, lkToExpr_benchPairShift_leaves, ih]
    omega

theorem lkShell_closedBench (k : ℕ) : lkShell (closedBench k) = 52 * k + 46 := by
  unfold lkShell closedBench
  simp only [lkToExpr, Hstar.Diffusion.Quadratic.Expr.leaves, tagTree_leaves,
    lkToExpr_benchSource_leaves]
  omega

/-- **Concrete parameter-free `SharedLevin` bound on `closedBench k`:**
`closedBench k` evaluates deterministically to `TOP` in `7 * k + 9` shared steps
and `3 * k + 4` heap cells, and Levin universal search under the concrete
margin-mixture prior `lkMarginMix` discovers it in cumulative work at most
`(32 / 3) * (Nat.log 4 (52 * k + 46) + 3)^2 * 4^(52 * k + 46) * (7 * k + 10)`. -/
theorem closedBench_concrete_sharedLevin_bound (k : ℕ) :
    ∃ (m : ℕ) (h' : Heap),
      DetSteps (7 * k + 9) (State.init (closedBench k)) ⟨h', 0, .top, Fin.elim0, []⟩ ∧
      h'.length = 3 * k + 4 ∧
      7 * k + 10 ≤ phaseAllowance lkMarginMix m (closedBench k) ∧
      cumulWork lkMarginMix m ≤
        (32 / 3 : ℝ) * ((Nat.log 4 (52 * k + 46) + 3 : ℕ) : ℝ) ^ 2 *
          (4 : ℝ) ^ (52 * k + 46) * ((7 * k + 10 : ℕ) : ℝ) := by
  obtain ⟨h', heval, hlen⟩ := closedBench_linear_shared_eval k
  obtain ⟨m, hall, hwork, _, _⟩ := lkMarginMix_sharedDet_levinSearch_le heval
  rw [lkShell_closedBench] at hwork
  exact ⟨m, h', heval, hlen, hall, hwork⟩

end Hstar.LambdaKappa.SharedMachine
