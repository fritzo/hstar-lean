module

public import Hstar.Diffusion.TermClockConductance
public import Hstar.Constants
import Mathlib.Data.Fintype.Perm

/-!
# Renormalized Levin coding, right-core fiber factorization, and algebraic multiplicity

This module investigates Conjecture C1 from `doc/fiber-entropy-conjectures.md`:
whether fiber degeneracy `R(c) = Z_c / w*(c)` is governed solely by local
neutral `K`-wrapping `(1 - δ)^(-L*(c))` or receives additional exponential
contributions from algebraic/algorithmic multiplicity.

Main results:
1. **Exact right-core fiber identity:** Using `Term.rightCoreEquiv`, every
   behavioral fiber partition function factors exactly as
   `G.fiberWeight c = ∑' r : RightCoreFiber c, G.weight r.1 * (1 - G.delta)^(-L(r.1))`,
   cleanly separating local neutral `K`-wrapping from right-core multiplicity.
2. **Exact-weight `J`-commutativity multiplicity:** Independently commuting
   syntactic `J a b` subterms with `denote a ≠ denote b` (`Term.asymJCount`)
   produces `2^(t.asymJCount)` pairwise distinct right-core terms of the exact
   same weight and leaf count in the same fiber, yielding
   `2^(t.asymJCount) * G.weight t * (1 - G.delta)^(-L(t)) ≤ G.fiberWeight (denote t)`.
3. **Maximal fiber weight, renormalized coding exponent, and cold-limit separation:**
   Every represented fiber attains its maximum term weight `G.maxFiberWeight c`
   at a right-core representative (`GrammarWeights.exists_maxFiberWeight_rep`,
   `GrammarWeights.isRightCore_of_maximalWeight`). For `uniformSizeGrammar β`
   with `β ≥ log 12`, the renormalized coding exponent `γ_β(c)` satisfies the
   exact universal bounds
   `0 < γ_β(c) < 1 - log((1 - δ_β)⁻¹) / β - asymJCount(t*) * log 2 / (β * L*(c))`.
   As `β → ∞`, `δ_β → 0` so local `K`-wrapping vanishes (`(1 - δ_β)^(-L) → 1`),
   yet `S ⊔ K` (`minLeafCount = 3`) satisfies `R_β(S ⊔ K) ≥ 2 * (1 - δ_β)^(-3) ≥ 2`
   uniformly for all `β ≥ log 12`, refuting pure `K`-wrapping as the sole source
   of fiber degeneracy.
4. **High-complexity classes with exponential same-weight right-core multiplicity:**
   Using a bitstring-antichain encoding whose finite subsets have pairwise distinct
   joins, `J`-chain permutations, and pigeonhole against raw terms, for every
   `k ≥ 2` there exists a represented behavior `c` with `minLeafCount c ≥ k * 2^k / 4`
   admitting at least `(2^k)! ≥ 2^((k - 1) * 2^(k - 1))` pairwise distinct
   right-core representatives of identical leaf count `L ≤ C * k * 2^k` and
   identical weight `G.weight r` for every `G : GrammarWeights`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal

local notation "TOP" => (Top.top : Hstar.Observation.Behavior)

namespace Hstar.Diffusion

/-! ### 1. Exact right-core fiber identity -/

/-- Right-core representatives of a behavioral class `c`. -/
abbrev RightCoreFiber (c : Observation.Behavior) : Type :=
  {r : Term // r.IsRightCore ∧ (Algebra.denote r : Observation.Behavior) = c}

namespace GrammarWeights

variable (G : GrammarWeights)

private theorem tsum_ofReal_listWeight_eq (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∑' us : List Term, ENNReal.ofReal (G.listWeight us) = ENNReal.ofReal ((1 - G.delta)⁻¹) := by
  have h1md_pos : 0 < 1 - G.delta := G.one_sub_delta_pos critical
  have hprob : ∑' us : List Term, ENNReal.ofReal (G.listProb us) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun us => (G.listProb_pos critical us).le)
      (G.summable_listProb critical), G.tsum_listProb critical, ENNReal.ofReal_one]
  have hmul : ENNReal.ofReal (1 - G.delta) *
      ∑' us : List Term, ENNReal.ofReal (G.listWeight us) = 1 := by
    rw [← ENNReal.tsum_mul_left, ← hprob]
    apply tsum_congr
    intro us
    rw [← ENNReal.ofReal_mul h1md_pos.le]
    rfl
  have hmul' := congrArg (fun x => ENNReal.ofReal ((1 - G.delta)⁻¹) * x) hmul
  simp only [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1md_pos.le),
    inv_mul_cancel₀ h1md_pos.ne', ENNReal.ofReal_one, one_mul] at hmul'
  exact hmul'

private def listTupleConsEquiv' (n : ℕ) :
    Term.ListTuple (n + 1) ≃ List Term × Term.ListTuple n where
  toFun v := match v with | .cons x xs => (x, xs)
  invFun p := .cons p.1 p.2
  left_inv v := by cases v; rfl
  right_inv p := by rcases p with ⟨x, xs⟩; rfl

private theorem listTuple_prod_listWeight_pos {m : ℕ} (v : Term.ListTuple m) :
    0 < Term.ListTuple.prod G.listWeight v := by
  induction v with
  | nil => exact zero_lt_one
  | cons x xs ih => exact mul_pos (G.listWeight_pos x) ih

private theorem tsum_ofReal_listTuple_prod_listWeight (critical : 4 * G.app * G.leafWeight ≤ 1)
    (m : ℕ) :
    ∑' v : Term.ListTuple m, ENNReal.ofReal (Term.ListTuple.prod G.listWeight v) =
      ENNReal.ofReal (((1 - G.delta)⁻¹) ^ m) := by
  induction m with
  | zero =>
    have huniq : ∀ v : Term.ListTuple 0, v = .nil := fun v => by cases v; rfl
    rw [tsum_eq_single Term.ListTuple.nil (fun v hv => (hv (huniq v)).elim)]
    simp [Term.ListTuple.prod_nil]
  | succ n ih =>
    rw [← (listTupleConsEquiv' n).symm.tsum_eq, ENNReal.tsum_prod']
    have hcongr : ∀ (u : List Term) (v : Term.ListTuple n),
        ENNReal.ofReal (Term.ListTuple.prod G.listWeight ((listTupleConsEquiv' n).symm (u, v))) =
          ENNReal.ofReal (G.listWeight u) * ENNReal.ofReal (Term.ListTuple.prod G.listWeight v) := by
      intro u v
      change ENNReal.ofReal (G.listWeight u * Term.ListTuple.prod G.listWeight v) = _
      rw [ENNReal.ofReal_mul (G.listWeight_pos u).le]
    simp_rw [hcongr, ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right,
      G.tsum_ofReal_listWeight_eq critical,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (G.one_sub_delta_pos critical).le), pow_succ']

theorem tsum_ofReal_applyFullRightWrappers (critical : 4 * G.app * G.leafWeight ≤ 1) (r : Term) :
    ∑' w : Term.FullRightWrappers r, ENNReal.ofReal (G.weight (Term.applyFullRightWrappers r w)) =
      ENNReal.ofReal (G.weight r * (1 - G.delta) ^ (-(r.leafCount : ℤ))) := by
  have hpow : (1 - G.delta) ^ (-(r.leafCount : ℤ)) = ((1 - G.delta)⁻¹) ^ r.leafCount := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
  rw [hpow, ENNReal.ofReal_mul (G.weight_pos r).le,
    ← G.tsum_ofReal_listTuple_prod_listWeight critical r.leafCount,
    ← (Term.fullRightWrappersEquiv r).tsum_eq, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  rw [G.weight_applyFullRightWrappers r w, ENNReal.ofReal_mul (G.weight_pos r).le]

private theorem rightCore_term_nonneg (critical : 4 * G.app * G.leafWeight ≤ 1) (r : Term) :
    0 ≤ G.weight r * (1 - G.delta) ^ (-(r.leafCount : ℤ)) := by
  rw [zpow_neg, zpow_natCast]
  exact mul_nonneg (G.weight_pos r).le (inv_nonneg.mpr (pow_nonneg (G.one_sub_delta_pos critical).le _))

private theorem tsum_ofReal_rightCore_totalWeight (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∑' r : {r : Term // r.IsRightCore},
      ENNReal.ofReal (G.weight r.1 * (1 - G.delta) ^ (-(r.1.leafCount : ℤ))) =
      ENNReal.ofReal G.totalWeight := by
  rw [totalWeight, ENNReal.ofReal_tsum_of_nonneg (fun t => (G.weight_pos t).le)
    (G.summable_weight critical), ← Term.rightCoreEquiv.symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro r
  exact (G.tsum_ofReal_applyFullRightWrappers critical r.1).symm

theorem summable_rightCore_totalWeight (critical : 4 * G.app * G.leafWeight ≤ 1) :
    Summable (fun r : {r : Term // r.IsRightCore} =>
      G.weight r.1 * (1 - G.delta) ^ (-(r.1.leafCount : ℤ))) :=
  (ENNReal.summable_toReal (by
    rw [G.tsum_ofReal_rightCore_totalWeight critical]
    exact ENNReal.ofReal_ne_top)).congr fun r =>
    ENNReal.toReal_ofReal (G.rightCore_term_nonneg critical r.1)

/-- Exact right-core factorization of the full grammar partition function `G.totalWeight`. -/
theorem totalWeight_eq_tsum_rightCore (critical : 4 * G.app * G.leafWeight ≤ 1) :
    G.totalWeight = ∑' r : {r : Term // r.IsRightCore},
      G.weight r.1 * (1 - G.delta) ^ (-(r.1.leafCount : ℤ)) := by
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun r : {r : Term // r.IsRightCore} =>
      G.rightCore_term_nonneg critical r.1) (G.summable_rightCore_totalWeight critical)
  have heq := h1.trans (G.tsum_ofReal_rightCore_totalWeight critical)
  exact ((ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun r : {r : Term // r.IsRightCore} => G.rightCore_term_nonneg critical r.1)
    (G.totalWeight_pos critical).le).mp heq).symm

private theorem tsum_ofReal_rightCoreFiber (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) :
    ∑' r : RightCoreFiber c,
      ENNReal.ofReal (G.weight r.1 * (1 - G.delta) ^ (-(r.1.leafCount : ℤ))) =
      ENNReal.ofReal (G.fiberWeight c) := by
  classical
  rw [fiberWeight, ENNReal.ofReal_tsum_of_nonneg (G.fiberTermWeight_nonneg c)
    (G.summable_fiberTermWeight critical c), ← Term.rightCoreEquiv.symm.tsum_eq, ENNReal.tsum_sigma']
  have hsub : ∑' r : RightCoreFiber c,
      ENNReal.ofReal (G.weight r.1 * (1 - G.delta) ^ (-(r.1.leafCount : ℤ))) =
      ∑' r : {r : Term // r.IsRightCore},
        if (Algebra.denote r.1 : Observation.Behavior) = c then
          ENNReal.ofReal (G.weight r.1 * (1 - G.delta) ^ (-(r.1.leafCount : ℤ)))
        else 0 := by
    let S : Set {r : Term // r.IsRightCore} :=
      {r | (Algebra.denote r.1 : Observation.Behavior) = c}
    let e : RightCoreFiber c ≃ S :=
      { toFun := fun r => ⟨⟨r.1, r.2.1⟩, r.2.2⟩
        invFun := fun r => ⟨r.1.1, r.1.2, r.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.symm.tsum_eq]
    change ∑' r : S,
      ENNReal.ofReal (G.weight r.1.1 * (1 - G.delta) ^ (-(r.1.1.leafCount : ℤ))) = _
    rw [tsum_subtype S
      (fun r : {r : Term // r.IsRightCore} =>
        ENNReal.ofReal (G.weight r.1 * (1 - G.delta) ^ (-(r.1.leafCount : ℤ))))]
    apply tsum_congr
    intro r
    by_cases hr : (Algebra.denote r.1 : Observation.Behavior) = c <;>
      simp [S, Set.indicator, hr]
  rw [hsub]
  apply tsum_congr
  intro r
  by_cases hr : (Algebra.denote r.1 : Observation.Behavior) = c
  · simp only [hr, ite_true]
    rw [← G.tsum_ofReal_applyFullRightWrappers critical r.1]
    apply tsum_congr
    intro w
    have hden : (Algebra.denote (Term.applyFullRightWrappers r.1 w) : Observation.Behavior) = c :=
      (Term.applyFullRightWrappers_denote r.1 w).trans hr
    change ENNReal.ofReal (G.weight (Term.applyFullRightWrappers r.1 w)) =
      ENNReal.ofReal (G.fiberTermWeight c (Term.applyFullRightWrappers r.1 w))
    rw [fiberTermWeight, ite_eq_left hden]
  · simp only [hr, ite_false]
    have hzero : ∀ w : Term.FullRightWrappers r.1,
        ENNReal.ofReal (G.fiberTermWeight c (Term.applyFullRightWrappers r.1 w)) = 0 := by
      intro w
      have hne : (Algebra.denote (Term.applyFullRightWrappers r.1 w) : Observation.Behavior) ≠ c := by
        rw [Term.applyFullRightWrappers_denote]; exact hr
      rw [fiberTermWeight, ite_eq_right hne, ENNReal.ofReal_zero]
    change 0 = ∑' w : Term.FullRightWrappers r.1,
      ENNReal.ofReal (G.fiberTermWeight c (Term.applyFullRightWrappers r.1 w))
    simp [hzero]

theorem summable_rightCoreFiber (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) :
    Summable (fun r : RightCoreFiber c =>
      G.weight r.1 * (1 - G.delta) ^ (-(r.1.leafCount : ℤ))) :=
  (ENNReal.summable_toReal (by
    rw [G.tsum_ofReal_rightCoreFiber critical c]
    exact ENNReal.ofReal_ne_top)).congr fun r =>
    ENNReal.toReal_ofReal (G.rightCore_term_nonneg critical r.1)

/-- **Exact right-core fiber identity:** In the normalizable regime
`4 * G.app * G.leafWeight ≤ 1`, every behavioral fiber weight factors exactly
into a sum over right-core representatives weighted by local neutral `K`-wrapping
`(1 - G.delta)^(-L(r))`. -/
theorem fiberWeight_eq_tsum_rightCore (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) :
    G.fiberWeight c = ∑' r : RightCoreFiber c,
      G.weight r.1 * (1 - G.delta) ^ (-(r.1.leafCount : ℤ)) := by
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun r : RightCoreFiber c =>
      G.rightCore_term_nonneg critical r.1) (G.summable_rightCoreFiber critical c)
  have heq := h1.trans (G.tsum_ofReal_rightCoreFiber critical c)
  exact ((ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun r : RightCoreFiber c => G.rightCore_term_nonneg critical r.1)
    (G.fiberWeight_nonneg c)).mp heq).symm

/-- Any finite collection of pairwise distinct right-core representatives of `c`
contributes disjoint `K`-wrapper subfibers to `G.fiberWeight c`. -/
theorem sum_rightCore_le_fiberWeight (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} (S : Finset Term)
    (hS : ∀ r ∈ S, r.IsRightCore ∧ (Algebra.denote r : Observation.Behavior) = c) :
    ∑ r ∈ S, G.weight r * (1 - G.delta) ^ (-(r.leafCount : ℤ)) ≤ G.fiberWeight c := by
  classical
  rw [G.fiberWeight_eq_tsum_rightCore critical c]
  let S' : Finset (RightCoreFiber c) := S.attach.image fun x => ⟨x.1, hS x.1 x.2⟩
  have hsum_eq : ∑ r ∈ S, G.weight r * (1 - G.delta) ^ (-(r.leafCount : ℤ)) =
      ∑ r ∈ S', G.weight r.1 * (1 - G.delta) ^ (-(r.1.leafCount : ℤ)) := by
    rw [Finset.sum_image]
    · exact (Finset.sum_attach S fun r =>
        G.weight r * (1 - G.delta) ^ (-(r.leafCount : ℤ))).symm
    · intro x _ y _ h
      exact Subtype.ext (congrArg (fun z : RightCoreFiber c => z.1) h)
  rw [hsum_eq]
  exact (G.summable_rightCoreFiber critical c).sum_le_tsum S'
    (fun r _ => G.rightCore_term_nonneg critical r.1)

/-- Special case of `sum_rightCore_le_fiberWeight` when all right-core
representatives in `S` share the same weight `w` and leaf count `L`. -/
theorem card_mul_weight_le_fiberWeight_of_rightCore (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} {w : ℝ} {L : ℕ} (S : Finset Term)
    (hS : ∀ r ∈ S, r.IsRightCore ∧ (Algebra.denote r : Observation.Behavior) = c ∧
      G.weight r = w ∧ r.leafCount = L) :
    (S.card : ℝ) * w * (1 - G.delta) ^ (-(L : ℤ)) ≤ G.fiberWeight c := by
  have h := G.sum_rightCore_le_fiberWeight critical S (fun r hr => ⟨(hS r hr).1, (hS r hr).2.1⟩)
  have heq : ∑ r ∈ S, G.weight r * (1 - G.delta) ^ (-(r.leafCount : ℤ)) =
      (S.card : ℝ) * w * (1 - G.delta) ^ (-(L : ℤ)) := by
    calc
      ∑ r ∈ S, G.weight r * (1 - G.delta) ^ (-(r.leafCount : ℤ))
          = ∑ _r ∈ S, w * (1 - G.delta) ^ (-(L : ℤ)) :=
            Finset.sum_congr rfl fun r hr => by rw [(hS r hr).2.2.1, (hS r hr).2.2.2]
      _ = (S.card : ℝ) * (w * (1 - G.delta) ^ (-(L : ℤ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (S.card : ℝ) * w * (1 - G.delta) ^ (-(L : ℤ)) := by ring
  exact heq ▸ h

end GrammarWeights
end Hstar.Diffusion

/-! ### 2. Exact-weight `J`-commutativity multiplicity -/

namespace Hstar.Term

/-- Boolean indicator for whether two subterms denote distinct `H*`-behaviors. -/
noncomputable def asymJFlag (a b : Term) : Bool :=
  open Classical in
  decide ((Algebra.denote a : Observation.Behavior) ≠ Algebra.denote b)

theorem asymJFlag_eq_true_iff (a b : Term) :
    asymJFlag a b = true ↔ (Algebra.denote a : Observation.Behavior) ≠ Algebra.denote b := by
  classical
  simp [asymJFlag]

/-- Cast-free swap choice at a `J a b` node: `Bool` when `denote a ≠ denote b`, `Unit` otherwise. -/
def SwapBit : Bool → Type
  | true => Bool
  | false => Unit

instance instFintypeSwapBit (b : Bool) : Fintype (SwapBit b) := by
  cases b
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype Bool)

theorem card_SwapBit (b : Bool) : Fintype.card (SwapBit b) = 2 ^ (if b then 1 else 0) := by
  cases b <;> decide

/-- Apply a `SwapBit` choice to the two children of a `J`-application. -/
def applySwapBit : (b : Bool) → SwapBit b → Term → Term → Term
  | true, true, a', b' => .app (.app .j b') a'
  | true, false, a', b' => .app (.app .j a') b'
  | false, (), a', b' => .app (.app .j a') b'

/-- Number of syntactic `J a b` subterms in `t` whose arguments denote distinct
`H*`-behaviors. Independently commuting any subset of these subterms yields
`2^(asymJCount t)` pairwise distinct same-weight terms in the same fiber. -/
noncomputable def asymJCount : Term → ℕ
  | .s | .k | .j => 0
  | .app (.app .j a) b => (if asymJFlag a b then 1 else 0) + asymJCount a + asymJCount b
  | .app .s x => asymJCount x
  | .app .k x => asymJCount x
  | .app .j x => asymJCount x
  | .app (.app .s a) b => asymJCount a + asymJCount b
  | .app (.app .k a) b => asymJCount a + asymJCount b
  | .app (.app (.app f1 f2) a) b => asymJCount (.app (.app f1 f2) a) + asymJCount b

/-- Finite type of independent `J`-commutativity swap choices on a term `t`. -/
noncomputable def JSwaps : Term → Type
  | .s | .k | .j => Unit
  | .app (.app .j a) b => SwapBit (asymJFlag a b) × JSwaps a × JSwaps b
  | .app .s x => JSwaps x
  | .app .k x => JSwaps x
  | .app .j x => JSwaps x
  | .app (.app .s a) b => JSwaps a × JSwaps b
  | .app (.app .k a) b => JSwaps a × JSwaps b
  | .app (.app (.app f1 f2) a) b => JSwaps (.app (.app f1 f2) a) × JSwaps b

noncomputable instance instFintypeJSwaps : (t : Term) → Fintype (JSwaps t)
  | .s | .k | .j => inferInstanceAs (Fintype Unit)
  | .app (.app .j a) b =>
      letI := instFintypeJSwaps a
      letI := instFintypeJSwaps b
      inferInstanceAs (Fintype (SwapBit (asymJFlag a b) × JSwaps a × JSwaps b))
  | .app .s x => instFintypeJSwaps x
  | .app .k x => instFintypeJSwaps x
  | .app .j x => instFintypeJSwaps x
  | .app (.app .s a) b =>
      letI := instFintypeJSwaps a
      letI := instFintypeJSwaps b
      inferInstanceAs (Fintype (JSwaps a × JSwaps b))
  | .app (.app .k a) b =>
      letI := instFintypeJSwaps a
      letI := instFintypeJSwaps b
      inferInstanceAs (Fintype (JSwaps a × JSwaps b))
  | .app (.app (.app f1 f2) a) b =>
      letI := instFintypeJSwaps (.app (.app f1 f2) a)
      letI := instFintypeJSwaps b
      inferInstanceAs (Fintype (JSwaps (.app (.app f1 f2) a) × JSwaps b))

theorem card_JSwaps (t : Term) : Fintype.card (JSwaps t) = 2 ^ t.asymJCount := by
  match t with
  | .s | .k | .j =>
    change Fintype.card Unit = 2 ^ 0
    simp
  | .app (.app .j a) b =>
    have iha := card_JSwaps a
    have ihb := card_JSwaps b
    change Fintype.card (SwapBit (asymJFlag a b) × JSwaps a × JSwaps b) =
      2 ^ ((if asymJFlag a b then 1 else 0) + asymJCount a + asymJCount b)
    rw [Fintype.card_prod, Fintype.card_prod, card_SwapBit, iha, ihb, pow_add, pow_add, mul_assoc]
  | .app .s x | .app .k x | .app .j x => exact card_JSwaps x
  | .app (.app .s a) b | .app (.app .k a) b =>
    have iha := card_JSwaps a
    have ihb := card_JSwaps b
    change Fintype.card (JSwaps a × JSwaps b) = 2 ^ (asymJCount a + asymJCount b)
    rw [Fintype.card_prod, iha, ihb, pow_add]
  | .app (.app (.app f1 f2) a) b =>
    have iha := card_JSwaps (.app (.app f1 f2) a)
    have ihb := card_JSwaps b
    change Fintype.card (JSwaps (.app (.app f1 f2) a) × JSwaps b) =
      2 ^ (asymJCount (.app (.app f1 f2) a) + asymJCount b)
    rw [Fintype.card_prod, iha, ihb, pow_add]

/-- Apply a choice of `J`-commutativity swaps to a term `t`. -/
noncomputable def applyJSwaps : (t : Term) → JSwaps t → Term
  | .s, () => .s
  | .k, () => .k
  | .j, () => .j
  | .app (.app .j a) b, (sw, wa, wb) =>
      applySwapBit (asymJFlag a b) sw (applyJSwaps a wa) (applyJSwaps b wb)
  | .app .s x, wx => .app .s (applyJSwaps x wx)
  | .app .k x, wx => .app .k (applyJSwaps x wx)
  | .app .j x, wx => .app .j (applyJSwaps x wx)
  | .app (.app .s a) b, (wa, wb) => .app (.app .s (applyJSwaps a wa)) (applyJSwaps b wb)
  | .app (.app .k a) b, (wa, wb) => .app (.app .k (applyJSwaps a wa)) (applyJSwaps b wb)
  | .app (.app (.app f1 f2) a) b, (wf, wb) =>
      .app (applyJSwaps (.app (.app f1 f2) a) wf) (applyJSwaps b wb)

private theorem applySwapBit_denote (b : Bool) (sw : SwapBit b) (a' b' : Term) :
    (Algebra.denote (applySwapBit b sw a' b') : Observation.Behavior) =
      Algebra.denote a' ⊔ Algebra.denote b' := by
  cases b with
  | false => cases sw; rfl
  | true =>
    cases sw with
    | false => rfl
    | true => exact sup_comm _ _

private theorem applySwapBit_leafCount (b : Bool) (sw : SwapBit b) (a' b' : Term) :
    (applySwapBit b sw a' b').leafCount = 1 + a'.leafCount + b'.leafCount := by
  cases b with
  | false => cases sw; simp [applySwapBit]
  | true =>
    cases sw with
    | false => simp [applySwapBit]
    | true => simp [applySwapBit]; omega

private theorem applySwapBit_not_isOuterKWrap (b : Bool) (sw : SwapBit b) (a' b' : Term) :
    ¬ (applySwapBit b sw a' b').IsOuterKWrap := by
  cases b with
  | false => cases sw; simp [applySwapBit, IsOuterKWrap]
  | true => cases sw <;> simp [applySwapBit, IsOuterKWrap]

private theorem applySwapBit_ne_app_k (b : Bool) (sw : SwapBit b) (a' b' u : Term) :
    applySwapBit b sw a' b' ≠ .app .k u := by
  cases b with
  | false => cases sw; simp [applySwapBit]
  | true => cases sw <;> simp [applySwapBit]

private theorem applySwapBit_ne_k (b : Bool) (sw : SwapBit b) (a' b' : Term) :
    applySwapBit b sw a' b' ≠ .k := by
  cases b with
  | false => cases sw; simp [applySwapBit]
  | true => cases sw <;> simp [applySwapBit]

theorem applyJSwaps_denote (t : Term) (w : JSwaps t) :
    (Algebra.denote (applyJSwaps t w) : Observation.Behavior) = Algebra.denote t := by
  match t with
  | .s | .k | .j => cases w; rfl
  | .app (.app .j a) b =>
    rcases w with ⟨sw, wa, wb⟩
    change (Algebra.denote (applySwapBit (asymJFlag a b) sw (applyJSwaps a wa) (applyJSwaps b wb)) :
      Observation.Behavior) = Algebra.denote a ⊔ Algebra.denote b
    rw [applySwapBit_denote, applyJSwaps_denote a wa, applyJSwaps_denote b wb]
  | .app .s x =>
    change CombinatoryAlgebra.app (Algebra.denote .s) (Algebra.denote (applyJSwaps x w)) = _
    rw [applyJSwaps_denote x w]; rfl
  | .app .k x =>
    change CombinatoryAlgebra.app (Algebra.denote .k) (Algebra.denote (applyJSwaps x w)) = _
    rw [applyJSwaps_denote x w]; rfl
  | .app .j x =>
    change CombinatoryAlgebra.app (Algebra.denote .j) (Algebra.denote (applyJSwaps x w)) = _
    rw [applyJSwaps_denote x w]; rfl
  | .app (.app .s a) b =>
    rcases w with ⟨wa, wb⟩
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .s)
      (Algebra.denote (applyJSwaps a wa))) (Algebra.denote (applyJSwaps b wb)) = _
    rw [applyJSwaps_denote a wa, applyJSwaps_denote b wb]; rfl
  | .app (.app .k a) b =>
    rcases w with ⟨wa, wb⟩
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .k)
      (Algebra.denote (applyJSwaps a wa))) (Algebra.denote (applyJSwaps b wb)) = _
    rw [applyJSwaps_denote a wa, applyJSwaps_denote b wb]; rfl
  | .app (.app (.app f1 f2) a) b =>
    rcases w with ⟨wf, wb⟩
    change CombinatoryAlgebra.app (Algebra.denote (applyJSwaps (.app (.app f1 f2) a) wf))
      (Algebra.denote (applyJSwaps b wb)) = _
    rw [applyJSwaps_denote (.app (.app f1 f2) a) wf, applyJSwaps_denote b wb]; rfl

theorem applyJSwaps_leafCount (t : Term) (w : JSwaps t) :
    (applyJSwaps t w).leafCount = t.leafCount := by
  match t with
  | .s | .k | .j => cases w; rfl
  | .app (.app .j a) b =>
    rcases w with ⟨sw, wa, wb⟩
    simp only [applyJSwaps, applySwapBit_leafCount, applyJSwaps_leafCount a wa,
      applyJSwaps_leafCount b wb, leafCount_app, leafCount_j]
  | .app .s x | .app .k x | .app .j x =>
    simp only [applyJSwaps, leafCount_app, applyJSwaps_leafCount x w]
  | .app (.app .s a) b | .app (.app .k a) b =>
    rcases w with ⟨wa, wb⟩
    simp only [applyJSwaps, leafCount_app, applyJSwaps_leafCount a wa, applyJSwaps_leafCount b wb]
  | .app (.app (.app f1 f2) a) b =>
    rcases w with ⟨wf, wb⟩
    simp only [applyJSwaps, leafCount_app, applyJSwaps_leafCount (.app (.app f1 f2) a) wf,
      applyJSwaps_leafCount b wb]

private theorem applyJSwaps_eq_app_k_iff (t : Term) (w : JSwaps t) :
    (∃ u, applyJSwaps t w = .app .k u) ↔ (∃ u, t = .app .k u) := by
  match t with
  | .s | .k | .j => cases w; simp [applyJSwaps]
  | .app (.app .j a) b =>
    rcases w with ⟨sw, wa, wb⟩
    constructor
    · rintro ⟨u, hu⟩
      exact (applySwapBit_ne_app_k _ sw _ _ u hu).elim
    · rintro ⟨u, hu⟩; cases hu
  | .app .s x => simp [applyJSwaps]
  | .app .k x => simp [applyJSwaps]
  | .app .j x => simp [applyJSwaps]
  | .app (.app .s a) b => rcases w with ⟨wa, wb⟩; simp [applyJSwaps]
  | .app (.app .k a) b => rcases w with ⟨wa, wb⟩; simp [applyJSwaps]
  | .app (.app (.app f1 f2) a) b =>
    rcases w with ⟨wf, wb⟩
    constructor
    · rintro ⟨u, hu⟩
      have h1 : applyJSwaps (.app (.app f1 f2) a) wf = .k := (Term.app.inj hu).1
      cases f1 with
      | s | k => rcases wf with ⟨w1, w2⟩; simp [applyJSwaps] at h1
      | j => rcases wf with ⟨sw, w1, w2⟩; exact (applySwapBit_ne_k _ sw _ _ h1).elim
      | app g1 g2 => rcases wf with ⟨w1, w2⟩; simp [applyJSwaps] at h1
    · rintro ⟨u, hu⟩; cases hu

theorem applyJSwaps_isOuterKWrap_iff (t : Term) (w : JSwaps t) :
    (applyJSwaps t w).IsOuterKWrap ↔ t.IsOuterKWrap := by
  match t with
  | .s | .k | .j => cases w; simp [applyJSwaps, IsOuterKWrap]
  | .app (.app .j a) b =>
    rcases w with ⟨sw, wa, wb⟩
    change (applySwapBit (asymJFlag a b) sw (applyJSwaps a wa) (applyJSwaps b wb)).IsOuterKWrap ↔ False
    simp [applySwapBit_not_isOuterKWrap]
  | .app .s x | .app .k x | .app .j x => simp [applyJSwaps, IsOuterKWrap]
  | .app (.app .s a) b => rcases w with ⟨wa, wb⟩; simp [applyJSwaps, IsOuterKWrap]
  | .app (.app .k a) b => rcases w with ⟨wa, wb⟩; simp [applyJSwaps, IsOuterKWrap]
  | .app (.app (.app f1 f2) a) b =>
    rcases w with ⟨wf, wb⟩
    have hnot : ¬ ∃ u, applyJSwaps (.app (.app f1 f2) a) wf = .app .k u := by
      rw [applyJSwaps_eq_app_k_iff]
      rintro ⟨u, hu⟩
      cases hu
    cases h : applyJSwaps (.app (.app f1 f2) a) wf with
    | s | k | j => simp [applyJSwaps, h, IsOuterKWrap]
    | app g1 g2 =>
      cases g1 with
      | k => exact (hnot ⟨g2, h⟩).elim
      | s | j | app _ _ => simp [applyJSwaps, h, IsOuterKWrap]

theorem applyJSwaps_isRightCoreInner {t : Term} (ht : t.IsRightCoreInner) (w : JSwaps t) :
    (applyJSwaps t w).IsRightCoreInner := by
  match t with
  | .s | .k | .j => cases w; trivial
  | .app (.app .j a) b =>
    rcases w with ⟨sw, wa, wb⟩
    rcases ht with ⟨⟨_, hnota, hra⟩, hnotb, hrb⟩
    have ha' := applyJSwaps_isRightCoreInner hra wa
    have hb' := applyJSwaps_isRightCoreInner hrb wb
    have hnota' : ¬ (applyJSwaps a wa).IsOuterKWrap := by
      rw [applyJSwaps_isOuterKWrap_iff]; exact hnota
    have hnotb' : ¬ (applyJSwaps b wb).IsOuterKWrap := by
      rw [applyJSwaps_isOuterKWrap_iff]; exact hnotb
    change (applySwapBit (asymJFlag a b) sw (applyJSwaps a wa) (applyJSwaps b wb)).IsRightCoreInner
    generalize asymJFlag a b = flag at sw
    cases flag with
    | false => cases sw; exact ⟨⟨trivial, hnota', ha'⟩, hnotb', hb'⟩
    | true =>
      cases sw with
      | false => exact ⟨⟨trivial, hnota', ha'⟩, hnotb', hb'⟩
      | true => exact ⟨⟨trivial, hnotb', hb'⟩, hnota', ha'⟩
  | .app .s x | .app .k x | .app .j x =>
    change x.JSwaps at w
    rcases ht with ⟨_, hnotx, hrx⟩
    refine ⟨trivial, ?_, applyJSwaps_isRightCoreInner hrx w⟩
    rw [applyJSwaps_isOuterKWrap_iff]; exact hnotx
  | .app (.app .s a) b | .app (.app .k a) b =>
    rcases w with ⟨wa, wb⟩
    rcases ht with ⟨⟨_, hnota, hra⟩, hnotb, hrb⟩
    refine ⟨⟨trivial, ?_, applyJSwaps_isRightCoreInner hra wa⟩, ?_,
      applyJSwaps_isRightCoreInner hrb wb⟩
    · rw [applyJSwaps_isOuterKWrap_iff]; exact hnota
    · rw [applyJSwaps_isOuterKWrap_iff]; exact hnotb
  | .app (.app (.app f1 f2) a) b =>
    rcases w with ⟨wf, wb⟩
    rcases ht with ⟨hrf, hnotb, hrb⟩
    refine ⟨applyJSwaps_isRightCoreInner hrf wf, ?_, applyJSwaps_isRightCoreInner hrb wb⟩
    rw [applyJSwaps_isOuterKWrap_iff]; exact hnotb

theorem applyJSwaps_isRightCore {t : Term} (ht : t.IsRightCore) (w : JSwaps t) :
    (applyJSwaps t w).IsRightCore := by
  refine ⟨?_, applyJSwaps_isRightCoreInner ht.2 w⟩
  rw [applyJSwaps_isOuterKWrap_iff]
  exact ht.1

private theorem applySwapBit_inj {a b : Term} (flag : Bool)
    (hflag : flag = true → (Algebra.denote a : Observation.Behavior) ≠ Algebra.denote b)
    (sw₁ sw₂ : SwapBit flag) {wa₁ wa₂ : JSwaps a} {wb₁ wb₂ : JSwaps b}
    (iha : Function.Injective (applyJSwaps a)) (ihb : Function.Injective (applyJSwaps b))
    (heq : applySwapBit flag sw₁ (applyJSwaps a wa₁) (applyJSwaps b wb₁) =
      applySwapBit flag sw₂ (applyJSwaps a wa₂) (applyJSwaps b wb₂)) :
    sw₁ = sw₂ ∧ wa₁ = wa₂ ∧ wb₁ = wb₂ := by
  cases flag with
  | false =>
    cases sw₁; cases sw₂
    simp only [applySwapBit, Term.app.injEq, true_and] at heq
    exact ⟨rfl, iha heq.1, ihb heq.2⟩
  | true =>
    have hne := hflag rfl
    cases sw₁ <;> cases sw₂
    · simp only [applySwapBit, Term.app.injEq, true_and] at heq
      exact ⟨rfl, iha heq.1, ihb heq.2⟩
    · simp only [applySwapBit, Term.app.injEq, true_and] at heq
      have hden := congrArg (Algebra.denote : Term → Observation.Behavior) heq.1
      rw [applyJSwaps_denote, applyJSwaps_denote] at hden
      exact (hne hden).elim
    · simp only [applySwapBit, Term.app.injEq, true_and] at heq
      have hden := congrArg (Algebra.denote : Term → Observation.Behavior) heq.1
      rw [applyJSwaps_denote, applyJSwaps_denote] at hden
      exact (hne hden.symm).elim
    · simp only [applySwapBit, Term.app.injEq, true_and] at heq
      exact ⟨rfl, iha heq.2, ihb heq.1⟩

theorem applyJSwaps_injective (t : Term) : Function.Injective (applyJSwaps t) := by
  match t with
  | .s | .k | .j =>
    intro w₁ w₂ _; cases w₁; cases w₂; rfl
  | .app (.app .j a) b =>
    rintro ⟨sw₁, wa₁, wb₁⟩ ⟨sw₂, wa₂, wb₂⟩ heq
    obtain ⟨hsw, hwa, hwb⟩ := applySwapBit_inj (asymJFlag a b) (asymJFlag_eq_true_iff a b).mp
      sw₁ sw₂ (applyJSwaps_injective a) (applyJSwaps_injective b) heq
    exact Prod.ext hsw (Prod.ext hwa hwb)
  | .app .s x | .app .k x | .app .j x =>
    intro w₁ w₂ heq
    simp only [applyJSwaps, Term.app.injEq, true_and] at heq
    exact applyJSwaps_injective x heq
  | .app (.app .s a) b | .app (.app .k a) b =>
    rintro ⟨wa₁, wb₁⟩ ⟨wa₂, wb₂⟩ heq
    simp only [applyJSwaps, Term.app.injEq, true_and] at heq
    exact Prod.ext (applyJSwaps_injective a heq.1) (applyJSwaps_injective b heq.2)
  | .app (.app (.app f1 f2) a) b =>
    rintro ⟨wf₁, wb₁⟩ ⟨wf₂, wb₂⟩ heq
    simp only [applyJSwaps, Term.app.injEq] at heq
    exact Prod.ext (applyJSwaps_injective (.app (.app f1 f2) a) heq.1)
      (applyJSwaps_injective b heq.2)

end Hstar.Term

namespace Hstar.Diffusion.GrammarWeights

variable (G : GrammarWeights)

private theorem weight_applySwapBit (b : Bool) (sw : Term.SwapBit b) (a' b' : Term) :
    G.weight (Term.applySwapBit b sw a' b') = G.app ^ 2 * G.j * G.weight a' * G.weight b' := by
  cases b with
  | false => cases sw; simp only [Term.applySwapBit, weight]; ring
  | true => cases sw <;> (simp only [Term.applySwapBit, weight]; ring)

theorem weight_applyJSwaps (t : Term) (w : Term.JSwaps t) :
    G.weight (Term.applyJSwaps t w) = G.weight t := by
  match t with
  | .s | .k | .j => cases w; rfl
  | .app (.app .j a) b =>
    rcases w with ⟨sw, wa, wb⟩
    change G.weight (Term.applySwapBit (Term.asymJFlag a b) sw
      (Term.applyJSwaps a wa) (Term.applyJSwaps b wb)) = _
    rw [G.weight_applySwapBit, weight_applyJSwaps a wa, weight_applyJSwaps b wb]
    simp only [weight]; ring
  | .app .s x | .app .k x | .app .j x =>
    change x.JSwaps at w
    simp only [Term.applyJSwaps, weight, weight_applyJSwaps x w]
  | .app (.app .s a) b | .app (.app .k a) b =>
    rcases w with ⟨wa, wb⟩
    simp only [Term.applyJSwaps, weight, weight_applyJSwaps a wa, weight_applyJSwaps b wb]
  | .app (.app (.app f1 f2) a) b =>
    rcases w with ⟨wf, wb⟩
    simp only [Term.applyJSwaps, weight, weight_applyJSwaps (.app (.app f1 f2) a) wf,
      weight_applyJSwaps b wb]

/-- **Exact-weight `J`-commutativity + neutral-wrapping lower bound:**
Every right-core representative `t` contributes at least `2^(t.asymJCount)`
disjoint `K`-wrapper subfibers of identical weight `G.weight t` and leaf count
`t.leafCount`. -/
theorem two_pow_asymJCount_mul_weight_le_fiberWeight
    (critical : 4 * G.app * G.leafWeight ≤ 1) {t : Term} (ht : t.IsRightCore) :
    (2 : ℝ) ^ t.asymJCount * G.weight t * (1 - G.delta) ^ (-(t.leafCount : ℤ)) ≤
      G.fiberWeight (Algebra.denote t) := by
  classical
  let S : Finset Term := Finset.univ.image (Term.applyJSwaps t)
  have hcard : S.card = 2 ^ t.asymJCount := by
    rw [Finset.card_image_of_injective _ (Term.applyJSwaps_injective t),
      Finset.card_univ, Term.card_JSwaps]
  have hbound := G.card_mul_weight_le_fiberWeight_of_rightCore critical S
    (c := Algebra.denote t) (w := G.weight t) (L := t.leafCount) (by
      intro r hr
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨Term.applyJSwaps_isRightCore ht w, Term.applyJSwaps_denote t w,
        G.weight_applyJSwaps t w, Term.applyJSwaps_leafCount t w⟩)
  simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using hbound

end Hstar.Diffusion.GrammarWeights

/-! ### 3. Minimal leaf count, maximal fiber weight, and renormalized coding exponent -/

namespace Hstar.Diffusion

/-- Minimal leaf count among all SKJ terms denoting a behavior `c`. -/
noncomputable def minLeafCount (c : Observation.Behavior) : ℕ :=
  sInf {n : ℕ | ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c ∧ t.leafCount = n}

theorem exists_minLeafCount_rep {c : Observation.Behavior}
    (hc : ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c) :
    ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c ∧ t.leafCount = minLeafCount c := by
  obtain ⟨t₀, ht₀⟩ := hc
  have hne : {n : ℕ | ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c ∧
      t.leafCount = n}.Nonempty := ⟨t₀.leafCount, t₀, ht₀, rfl⟩
  exact Nat.sInf_mem hne

theorem minLeafCount_le {c : Observation.Behavior} {t : Term}
    (ht : (Algebra.denote t : Observation.Behavior) = c) :
    minLeafCount c ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, rfl⟩

theorem minLeafCount_pos {c : Observation.Behavior}
    (hc : ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c) :
    0 < minLeafCount c := by
  obtain ⟨t, _, hL⟩ := exists_minLeafCount_rep hc
  exact hL ▸ t.leafCount_pos

namespace GrammarWeights

variable (G : GrammarWeights)

/-- Maximal grammar weight `w*(c) = sup_{denote t = c} G.weight t` in fiber `c`. -/
noncomputable def maxFiberWeight (c : Observation.Behavior) : ℝ :=
  sSup {w : ℝ | ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c ∧ G.weight t = w}

theorem bddAbove_fiberWeights (critical : 4 * G.app * G.leafWeight ≤ 1)
    (c : Observation.Behavior) :
    BddAbove {w : ℝ | ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c ∧ G.weight t = w} := by
  refine ⟨G.totalWeight, ?_⟩
  rintro w ⟨t, _, rfl⟩
  exact (G.weight_le_fiberWeight critical t).trans (G.fiberWeight_le_totalWeight critical _)

theorem weight_le_maxFiberWeight (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} {t : Term}
    (ht : (Algebra.denote t : Observation.Behavior) = c) :
    G.weight t ≤ G.maxFiberWeight c :=
  le_csSup (G.bddAbove_fiberWeights critical c) ⟨t, ht, rfl⟩

/-- In the normalizable regime `4 * G.app * G.leafWeight ≤ 1`, the supremum
`G.maxFiberWeight c` is attained by an actual representative `t*` of `c`. -/
theorem exists_maxFiberWeight_rep (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} (hc : ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c) :
    ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c ∧ G.weight t = G.maxFiberWeight c := by
  classical
  obtain ⟨t₀, ht₀⟩ := hc
  have hfin : {t : Term | G.weight t₀ ≤ G.weight t}.Finite := by
    have htend : Tendsto G.weight cofinite (𝓝 0) :=
      (G.summable_weight critical).tendsto_cofinite_zero
    have hmem : Set.Iio (G.weight t₀) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (G.weight_pos t₀)
    have hev : ∀ᶠ t in cofinite, G.weight t < G.weight t₀ := htend.eventually hmem
    have hsub : {t : Term | G.weight t₀ ≤ G.weight t} ⊆ {t : Term | ¬ G.weight t < G.weight t₀} :=
      fun t ht => not_lt.mpr ht
    exact (Filter.mem_cofinite.mp hev).subset hsub
  let F : Finset Term := hfin.toFinset.filter fun t =>
    (Algebra.denote t : Observation.Behavior) = c
  have hF_ne : F.Nonempty :=
    ⟨t₀, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (le_refl (G.weight t₀)), ht₀⟩⟩
  obtain ⟨tstar, htstar_mem, htstar_max⟩ := F.exists_max_image G.weight hF_ne
  have htstar_den : (Algebra.denote tstar : Observation.Behavior) = c :=
    (Finset.mem_filter.mp htstar_mem).2
  refine ⟨tstar, htstar_den, le_antisymm (G.weight_le_maxFiberWeight critical htstar_den) ?_⟩
  refine csSup_le ⟨G.weight t₀, t₀, ht₀, rfl⟩ ?_
  rintro w ⟨u, hu, rfl⟩
  by_cases hle : G.weight t₀ ≤ G.weight u
  · exact htstar_max u (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hle, hu⟩)
  · have ht0_le : G.weight t₀ ≤ G.weight tstar :=
      htstar_max t₀ (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (le_refl (G.weight t₀)), ht₀⟩)
    linarith

theorem maxFiberWeight_pos (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} (hc : ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c) :
    0 < G.maxFiberWeight c := by
  obtain ⟨t, _, hwt⟩ := G.exists_maxFiberWeight_rep critical hc
  exact hwt ▸ G.weight_pos t

theorem maxFiberWeight_le_fiberWeight (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} (hc : ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c) :
    G.maxFiberWeight c ≤ G.fiberWeight c := by
  obtain ⟨t, ht, hwt⟩ := G.exists_maxFiberWeight_rep critical hc
  rw [← hwt, ← ht]
  exact G.weight_le_fiberWeight critical t

private theorem exists_heavier_of_not_isRightCoreInner (critical : 4 * G.app * G.leafWeight ≤ 1) :
    ∀ t : Term, ¬ t.IsRightCoreInner →
      ∃ u : Term, (Algebra.denote u : Observation.Behavior) = Algebra.denote t ∧
        G.weight t < G.weight u
  | .s, h | .k, h | .j, h => (h trivial).elim
  | .app f x, h => by
    have hnot : ¬ f.IsRightCoreInner ∨ x.IsOuterKWrap ∨ ¬ x.IsRightCoreInner := by
      by_contra hall
      push Not at hall
      exact h hall
    rcases hnot with hf | hxwrap | hx
    · obtain ⟨f', hden, hwt⟩ := exists_heavier_of_not_isRightCoreInner critical f hf
      refine ⟨.app f' x, ?_, ?_⟩
      · change CombinatoryAlgebra.app (Algebra.denote f') (Algebra.denote x) =
          CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote x)
        rw [hden]
      · simp only [weight]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hwt (G.weight_pos x)) G.app_pos
    · cases x with
      | s | k | j => exact hxwrap.elim
      | app x1 x2 =>
        cases x1 with
        | s | k | j => exact hxwrap.elim
        | app y1 y2 =>
          cases y1 with
          | s | j | app _ _ => exact hxwrap.elim
          | k =>
            have hlt : G.weight (.app (.app .k y2) x2) < G.weight y2 := by
              have hw : G.weight (.app (.app .k y2) x2) =
                  G.app ^ 2 * G.k * G.weight x2 * G.weight y2 := by
                simp only [weight]; ring
              have hle : G.app ^ 2 * G.k * G.weight x2 ≤ G.delta := by
                unfold delta
                have hxw : G.weight x2 ≤ G.totalWeight :=
                  (G.weight_le_fiberWeight critical x2).trans (G.fiberWeight_le_totalWeight critical _)
                exact mul_le_mul_of_nonneg_left hxw (mul_nonneg (sq_nonneg _) G.k_pos.le)
              have hlt1 : G.app ^ 2 * G.k * G.weight x2 < 1 :=
                hle.trans_lt (G.delta_lt_one critical)
              rw [hw]
              nlinarith [G.weight_pos y2]
            refine ⟨.app f y2, ?_, ?_⟩
            · change CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote y2) =
                CombinatoryAlgebra.app (Algebra.denote f)
                  (CombinatoryAlgebra.app (CombinatoryAlgebra.app CombinatoryAlgebra.k
                    (Algebra.denote y2)) (Algebra.denote x2))
              rw [CombinatoryAlgebra.app_k]
            · simp only [weight]
              exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt (G.weight_pos f)) G.app_pos
    · obtain ⟨x', hden, hwt⟩ := exists_heavier_of_not_isRightCoreInner critical x hx
      refine ⟨.app f x', ?_, ?_⟩
      · change CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote x') =
          CombinatoryAlgebra.app (Algebra.denote f) (Algebra.denote x)
        rw [hden]
      · simp only [weight]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hwt (G.weight_pos f)) G.app_pos

/-- Every maximal-weight representative in the normalizable regime is a right-core. -/
theorem isRightCore_of_maximalWeight (critical : 4 * G.app * G.leafWeight ≤ 1)
    {t : Term} (hmax : ∀ u : Term,
      (Algebra.denote u : Observation.Behavior) = Algebra.denote t → G.weight u ≤ G.weight t) :
    t.IsRightCore := by
  constructor
  · intro hwrap
    cases t with
    | s | k | j => exact hwrap.elim
    | app f x =>
      cases f with
      | s | k | j => exact hwrap.elim
      | app f1 f2 =>
        cases f1 with
        | s | j | app _ _ => exact hwrap.elim
        | k =>
          have hden : (Algebra.denote f2 : Observation.Behavior) =
              Algebra.denote (.app (.app .k f2) x) :=
            (CombinatoryAlgebra.app_k (Algebra.denote f2) (Algebra.denote x)).symm
          have hle := hmax f2 hden
          have hw : G.weight (.app (.app .k f2) x) =
              G.app ^ 2 * G.k * G.weight x * G.weight f2 := by
            simp only [weight]; ring
          have hdelta : G.app ^ 2 * G.k * G.weight x < 1 := by
            have hxw : G.weight x ≤ G.totalWeight :=
              (G.weight_le_fiberWeight critical x).trans (G.fiberWeight_le_totalWeight critical _)
            exact (mul_le_mul_of_nonneg_left hxw (mul_nonneg (sq_nonneg _) G.k_pos.le)).trans_lt
              (G.delta_lt_one critical)
          rw [hw] at hle
          nlinarith [G.weight_pos f2]
  · by_contra hnot
    obtain ⟨u, hden, hwt⟩ := G.exists_heavier_of_not_isRightCoreInner critical t hnot
    exact (hmax u hden).not_gt hwt

/-- Fiber degeneracy ratio `R(c) = Z_c / w*(c)`. -/
noncomputable def fiberDegeneracy (c : Observation.Behavior) : ℝ :=
  G.fiberWeight c / G.maxFiberWeight c

/-- Prior conditional on finite syntax `m(c) = Z_c / Z_raw`. -/
noncomputable def fiberPrior (c : Observation.Behavior) : ℝ :=
  G.fiberWeight c / G.totalWeight

/-- Kolmogorov / MDL description length `K(c) = -log w*(c)`. -/
noncomputable def kolmogorovLength (c : Observation.Behavior) : ℝ :=
  -Real.log (G.maxFiberWeight c)

/-- Renormalized coding exponent `γ(c) = (-log m(c)) / K(c)`. -/
noncomputable def renormalizedCodingExponent (c : Observation.Behavior) : ℝ :=
  (-Real.log (G.fiberPrior c)) / G.kolmogorovLength c

/-- Universal lower bound on fiber degeneracy combining exact-weight
`J`-commutativity and local neutral `K`-wrapping at any maximal-weight
representative `t` of `c`. -/
theorem fiberDegeneracy_ge_asymJ_neutral (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} {t : Term}
    (ht : (Algebra.denote t : Observation.Behavior) = c)
    (hwt : G.weight t = G.maxFiberWeight c) :
    (2 : ℝ) ^ t.asymJCount * (1 - G.delta) ^ (-(t.leafCount : ℤ)) ≤ G.fiberDegeneracy c := by
  have hmax : ∀ u : Term, (Algebra.denote u : Observation.Behavior) = Algebra.denote t →
      G.weight u ≤ G.weight t := by
    intro u hu
    rw [hwt]
    exact G.weight_le_maxFiberWeight critical (hu.trans ht)
  have hrc : t.IsRightCore := G.isRightCore_of_maximalWeight critical hmax
  have hmain := G.two_pow_asymJCount_mul_weight_le_fiberWeight critical hrc
  rw [ht, hwt] at hmain
  unfold fiberDegeneracy
  rw [le_div_iff₀ (hwt ▸ G.weight_pos t)]
  linarith

theorem fiberDegeneracy_ge_two_pow_asymJCount (critical : 4 * G.app * G.leafWeight ≤ 1)
    {c : Observation.Behavior} {t : Term}
    (ht : (Algebra.denote t : Observation.Behavior) = c)
    (hwt : G.weight t = G.maxFiberWeight c) :
    (2 : ℝ) ^ t.asymJCount ≤ G.fiberDegeneracy c := by
  have h1 := G.fiberDegeneracy_ge_asymJ_neutral critical ht hwt
  have hge1 : (1 : ℝ) ≤ (1 - G.delta) ^ (-(t.leafCount : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    have hinv : (1 : ℝ) ≤ (1 - G.delta)⁻¹ := by
      rw [one_le_inv₀ (G.one_sub_delta_pos critical)]
      linarith [G.delta_pos critical]
    exact one_le_pow₀ hinv
  have h2 : (2 : ℝ) ^ t.asymJCount * 1 ≤
      (2 : ℝ) ^ t.asymJCount * (1 - G.delta) ^ (-(t.leafCount : ℤ)) :=
    mul_le_mul_of_nonneg_left hge1 (by positivity)
  linarith

/-! ### 3B. Uniform size-discounted grammar `uniformSizeGrammar β` and cold limit `β → ∞` -/

theorem uniformSizeGrammar_critical_of_ge_log_twelve {β : ℝ} (hβ : Real.log 12 ≤ β) :
    4 * (uniformSizeGrammar β).app * (uniformSizeGrammar β).leafWeight ≤ 1 := by
  rw [uniformSizeGrammar_leafWeight]
  change 4 * 1 * (3 * Real.exp (-β)) ≤ 1
  have hexp : Real.exp (-β) ≤ Real.exp (-Real.log 12) :=
    Real.exp_le_exp.mpr (neg_le_neg hβ)
  have h12 : Real.exp (-Real.log 12) = 1 / 12 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 12)]; norm_num
  linarith

theorem uniformSizeGrammar_totalWeight_le_half {β : ℝ} (hβ : Real.log 12 ≤ β) :
    (uniformSizeGrammar β).totalWeight ≤ 1 / 2 := by
  have hcrit := uniformSizeGrammar_critical_of_ge_log_twelve hβ
  have hle := (uniformSizeGrammar β).totalWeight_le hcrit
  rw [uniformSizeGrammar_leafWeight] at hle
  have hexp : Real.exp (-β) ≤ Real.exp (-Real.log 12) :=
    Real.exp_le_exp.mpr (neg_le_neg hβ)
  have h12 : Real.exp (-Real.log 12) = 1 / 12 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 12)]; norm_num
  linarith

theorem uniformSizeGrammar_delta_le {β : ℝ} (hβ : Real.log 12 ≤ β) :
    (uniformSizeGrammar β).delta ≤ 6 * Real.exp (-2 * β) := by
  have hcrit := uniformSizeGrammar_critical_of_ge_log_twelve hβ
  unfold delta
  have hZ := (uniformSizeGrammar β).totalWeight_le hcrit
  rw [uniformSizeGrammar_leafWeight] at hZ
  change 1 ^ 2 * Real.exp (-β) * (uniformSizeGrammar β).totalWeight ≤ 6 * Real.exp (-2 * β)
  have h1 : 1 ^ 2 * Real.exp (-β) * (uniformSizeGrammar β).totalWeight ≤
      Real.exp (-β) * (2 * (3 * Real.exp (-β))) := by
    rw [one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le
  have h2 : Real.exp (-β) * (2 * (3 * Real.exp (-β))) = 6 * Real.exp (-2 * β) := by
    have hexp : Real.exp (-β) * Real.exp (-β) = Real.exp (-2 * β) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  linarith

/-- In the cold limit `β → ∞`, the neutral `K`-wrapping branching factor
`δ_β → 0` exponentially fast (`O(e^{-2β})`), so pure local `K`-wrapping
`(1 - δ_β)^(-L) → 1`. -/
theorem tendsto_uniformSizeGrammar_delta_zero :
    Tendsto (fun β : ℝ => (uniformSizeGrammar β).delta) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by
    have h1 : Tendsto (fun β : ℝ => -2 * β) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (6 : ℝ))
  · filter_upwards [eventually_ge_atTop (Real.log 12)] with β hβ
    exact ((uniformSizeGrammar β).delta_pos (uniformSizeGrammar_critical_of_ge_log_twelve hβ)).le
  · filter_upwards [eventually_ge_atTop (Real.log 12)] with β hβ
    simpa [neg_mul] using uniformSizeGrammar_delta_le hβ

theorem uniformSizeGrammar_maxFiberWeight {β : ℝ} (hβ : Real.log 12 ≤ β)
    {c : Observation.Behavior} (hc : ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c) :
    (uniformSizeGrammar β).maxFiberWeight c = Real.exp (-β * (minLeafCount c : ℝ)) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.log_pos (by norm_num)) hβ
  have hcrit := uniformSizeGrammar_critical_of_ge_log_twelve hβ
  obtain ⟨tstar, htstar, hLstar⟩ := exists_minLeafCount_rep hc
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨(uniformSizeGrammar β).weight tstar, tstar, htstar, rfl⟩ ?_
    rintro w ⟨u, hu, rfl⟩
    rw [uniformSizeGrammar_weight]
    apply Real.exp_le_exp.mpr
    have hle : (minLeafCount c : ℝ) ≤ (u.leafCount : ℝ) := by exact_mod_cast minLeafCount_le hu
    nlinarith
  · have hle := (uniformSizeGrammar β).weight_le_maxFiberWeight hcrit htstar
    rwa [uniformSizeGrammar_weight, hLstar] at hle

theorem uniformSizeGrammar_kolmogorovLength {β : ℝ} (hβ : Real.log 12 ≤ β)
    {c : Observation.Behavior} (hc : ∃ t : Term, (Algebra.denote t : Observation.Behavior) = c) :
    (uniformSizeGrammar β).kolmogorovLength c = β * (minLeafCount c : ℝ) := by
  unfold kolmogorovLength
  rw [uniformSizeGrammar_maxFiberWeight hβ hc, Real.log_exp]
  ring

/-- **Universal exact bounds on the renormalized coding exponent `γ_β(c)`:**
For every inverse temperature `β ≥ log 12`, every represented class `c`, and
every minimal-leafCount representative `t` of `c`:
`0 < γ_β(c) < 1 - log((1 - δ_β)⁻¹) / β - asymJCount(t) * log 2 / (β * L*(c))`. -/
theorem renormalizedCodingExponent_uniformSize_bounds {β : ℝ} (hβ : Real.log 12 ≤ β)
    {c : Observation.Behavior} {t : Term}
    (ht : (Algebra.denote t : Observation.Behavior) = c)
    (hmin : t.leafCount = minLeafCount c) :
    0 < (uniformSizeGrammar β).renormalizedCodingExponent c ∧
    (uniformSizeGrammar β).renormalizedCodingExponent c <
      1 - Real.log ((1 - (uniformSizeGrammar β).delta)⁻¹) / β -
        (t.asymJCount : ℝ) * Real.log 2 / (β * (minLeafCount c : ℝ)) := by
  classical
  let G := uniformSizeGrammar β
  have hcrit : 4 * G.app * G.leafWeight ≤ 1 := uniformSizeGrammar_critical_of_ge_log_twelve hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.log_pos (by norm_num)) hβ
  have hc : ∃ u : Term, (Algebra.denote u : Observation.Behavior) = c := ⟨t, ht⟩
  have hL_pos : (0 : ℝ) < (minLeafCount c : ℝ) := by exact_mod_cast minLeafCount_pos hc
  have hK_eq : G.kolmogorovLength c = β * (minLeafCount c : ℝ) :=
    uniformSizeGrammar_kolmogorovLength hβ hc
  have hK_pos : 0 < G.kolmogorovLength c := by rw [hK_eq]; positivity
  have hZ_pos : 0 < G.totalWeight := G.totalWeight_pos hcrit
  have hZ_lt_one : G.totalWeight < 1 :=
    (uniformSizeGrammar_totalWeight_le_half hβ).trans_lt (by norm_num)
  have hfib_pos : 0 < G.fiberWeight c := G.fiberWeight_pos hcrit hc
  have hfib_lt_Z : G.fiberWeight c < G.totalWeight := by
    have hother : ∃ u : Term, (Algebra.denote u : Observation.Behavior) ≠ c := by
      by_cases hbot : c = ⊥
      · exact ⟨.top, by rw [Observation.Behavior.denote_top, hbot]; exact _root_.top_ne_bot⟩
      · exact ⟨.bottom, by rw [Observation.Behavior.denote_bottom]; exact Ne.symm hbot⟩
    obtain ⟨u, hu⟩ := hother
    have hsum : G.fiberWeight c + G.fiberWeight (Algebra.denote u) ≤ G.totalWeight := by
      let c₁ : RepresentedBehavior := ⟨c, hc⟩
      let c₂ : RepresentedBehavior := ⟨Algebra.denote u, ⟨u, rfl⟩⟩
      have hne : c₁ ≠ c₂ := fun h => hu (congrArg Subtype.val h).symm
      have h2 := (G.summable_fiberWeight_represented hcrit).sum_le_tsum ({c₁, c₂} : Finset _)
        (fun x _ => G.fiberWeight_nonneg x.1)
      rw [Finset.sum_pair hne, G.tsum_fiberWeight_represented hcrit] at h2
      exact h2
    have hu_pos : 0 < G.fiberWeight (Algebra.denote u) := G.fiberWeight_pos hcrit ⟨u, rfl⟩
    linarith
  have hprior_pos : 0 < G.fiberPrior c := div_pos hfib_pos hZ_pos
  have hprior_lt_one : G.fiberPrior c < 1 := (div_lt_one hZ_pos).mpr hfib_lt_Z
  constructor
  · unfold renormalizedCodingExponent
    exact div_pos (neg_pos.mpr (Real.log_neg hprior_pos hprior_lt_one)) hK_pos
  · have hwt : G.weight t = G.maxFiberWeight c := by
      rw [uniformSizeGrammar_weight, hmin, uniformSizeGrammar_maxFiberWeight hβ hc]
    have hdeg := G.fiberDegeneracy_ge_asymJ_neutral hcrit ht hwt
    have h1md_pos : 0 < 1 - G.delta := G.one_sub_delta_pos hcrit
    have hpow_eq : (1 - G.delta) ^ (-(t.leafCount : ℤ)) = ((1 - G.delta)⁻¹) ^ t.leafCount := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
    rw [hpow_eq, hmin] at hdeg
    have hmax_pos : 0 < G.maxFiberWeight c := G.maxFiberWeight_pos hcrit hc
    have hprod : (2 : ℝ) ^ t.asymJCount * ((1 - G.delta)⁻¹) ^ minLeafCount c * G.maxFiberWeight c ≤
        G.fiberWeight c := by
      unfold fiberDegeneracy at hdeg
      exact (le_div_iff₀ hmax_pos).mp hdeg
    have hlhs_pos : 0 < (2 : ℝ) ^ t.asymJCount * ((1 - G.delta)⁻¹) ^ minLeafCount c *
        G.maxFiberWeight c := by positivity
    have hlog := Real.log_le_log hlhs_pos hprod
    rw [Real.log_mul (by positivity) hmax_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
    have hlogZ_neg : Real.log G.totalWeight < 0 := Real.log_neg hZ_pos hZ_lt_one
    have hlog_prior : -Real.log (G.fiberPrior c) <
        G.kolmogorovLength c - (minLeafCount c : ℝ) * Real.log ((1 - G.delta)⁻¹) -
          (t.asymJCount : ℝ) * Real.log 2 := by
      unfold fiberPrior kolmogorovLength
      rw [Real.log_div hfib_pos.ne' hZ_pos.ne']
      linarith
    unfold renormalizedCodingExponent
    rw [div_lt_iff₀ hK_pos]
    have hrew : (1 - Real.log ((1 - G.delta)⁻¹) / β -
        (t.asymJCount : ℝ) * Real.log 2 / (β * (minLeafCount c : ℝ))) * G.kolmogorovLength c =
        G.kolmogorovLength c - (minLeafCount c : ℝ) * Real.log ((1 - G.delta)⁻¹) -
          (t.asymJCount : ℝ) * Real.log 2 := by
      rw [hK_eq]
      field_simp [hβ_pos.ne', hL_pos.ne']
    linarith

/-! ### 3C. Explicit cold-limit separation witness: `S ⊔ K` has `minLeafCount = 3` and `R_β ≥ 2` -/

private theorem beh_app_bot (x : Observation.Behavior) :
    CombinatoryAlgebra.app (⊥ : Observation.Behavior) x = ⊥ :=
  Observation.Behavior.bot_apply x

private theorem beh_app_top (x : Observation.Behavior) :
    CombinatoryAlgebra.app TOP x = TOP :=
  Observation.Behavior.top_apply x

private theorem beh_app_sup (f g x : Observation.Behavior) :
    CombinatoryAlgebra.app (f ⊔ g) x = CombinatoryAlgebra.app f x ⊔ CombinatoryAlgebra.app g x :=
  Observation.Behavior.sup_app f g x

private theorem beh_app_id (x : Observation.Behavior) :
    CombinatoryAlgebra.app (Algebra.denote .identity : Observation.Behavior) x = x :=
  Algebra.identity_apply x

private theorem beh_app_s (f g x : Observation.Behavior) :
    CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (Algebra.denote .s : Observation.Behavior) f) g) x =
      CombinatoryAlgebra.app (CombinatoryAlgebra.app f x) (CombinatoryAlgebra.app g x) :=
  CombinatoryAlgebra.app_s f g x

private theorem beh_app_k (x y : Observation.Behavior) :
    CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (Algebra.denote .k : Observation.Behavior) x) y = x :=
  CombinatoryAlgebra.app_k x y

private theorem beh_app_j (x y : Observation.Behavior) :
    CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (Algebra.denote .j : Observation.Behavior) x) y = x ⊔ y :=
  rfl

private theorem denote_join_s_k_probe1 :
    CombinatoryAlgebra.app
      (CombinatoryAlgebra.app
        (CombinatoryAlgebra.app
          (CombinatoryAlgebra.app (Algebra.denote (.app (.app .j .s) .k) : Observation.Behavior) ⊥)
          TOP)
        ⊥)
      ⊥ = ⊥ := by
  change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
    (CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (Algebra.denote .j : Observation.Behavior) (Algebra.denote .s)) (Algebra.denote .k))
      ⊥) TOP) ⊥) ⊥ = ⊥
  simp only [beh_app_j, beh_app_sup, beh_app_s, beh_app_k, beh_app_bot, sup_idem]

private theorem denote_s_ne_join_s_k :
    (Algebra.denote .s : Observation.Behavior) ≠ Algebra.denote (.app (.app .j .s) .k) := by
  intro h
  let ki : Observation.Behavior := Algebra.denote (.app .k .identity)
  have hki : ∀ a b : Observation.Behavior,
      CombinatoryAlgebra.app (CombinatoryAlgebra.app ki a) b = b := fun a b => by
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.app (Algebra.denote .k) (Algebra.denote .identity)) a) b = b
    rw [beh_app_k, beh_app_id]
  have happ := congrArg (fun f : Observation.Behavior =>
    CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.app (CombinatoryAlgebra.app f ki) ⊥) ⊥) TOP) h
  have hlhs : CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .s : Observation.Behavior) ki)
        ⊥) ⊥) TOP = ⊥ := by
    rw [beh_app_s, beh_app_bot, hki ⊥ ⊥, beh_app_bot]
  have hrhs : CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.app (CombinatoryAlgebra.app
        (Algebra.denote (.app (.app .j .s) .k) : Observation.Behavior) ki) ⊥) ⊥) TOP = TOP := by
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
        (Algebra.denote .j : Observation.Behavior) (Algebra.denote .s)) (Algebra.denote .k))
        ki) ⊥) ⊥) TOP = TOP
    simp only [beh_app_j, beh_app_sup, beh_app_k, hki ⊥ TOP, sup_top_eq]
  rw [hlhs, hrhs] at happ
  exact Observation.Behavior.bot_ne_top happ

private theorem denote_k_ne_join_s_k :
    (Algebra.denote .k : Observation.Behavior) ≠ Algebra.denote (.app (.app .j .s) .k) := by
  intro h
  let idB : Observation.Behavior := Algebra.denote .identity
  let kB : Observation.Behavior := Algebra.denote .k
  have happ := congrArg (fun f : Observation.Behavior =>
    CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.app (CombinatoryAlgebra.app f idB) TOP) kB) ⊥) ⊥) h
  have hlhs : CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .k : Observation.Behavior) idB)
        TOP) kB) ⊥) ⊥ = ⊥ := by
    dsimp only [idB, kB]
    rw [beh_app_k, beh_app_id, beh_app_k]
  have hrhs : CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.app (CombinatoryAlgebra.app
        (Algebra.denote (.app (.app .j .s) .k) : Observation.Behavior) idB) TOP) kB) ⊥) ⊥ = TOP := by
    dsimp only [idB, kB]
    change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
        (CombinatoryAlgebra.app (Algebra.denote .j : Observation.Behavior) (Algebra.denote .s))
          (Algebra.denote .k)) (Algebra.denote .identity)) TOP) (Algebra.denote .k)) ⊥) ⊥ = TOP
    simp only [beh_app_j, beh_app_sup, beh_app_s, beh_app_id, beh_app_top, beh_app_k, top_sup_eq]
  rw [hlhs, hrhs] at happ
  exact Observation.Behavior.bot_ne_top happ

private theorem denote_s_ne_k :
    (Algebra.denote .s : Observation.Behavior) ≠ Algebra.denote .k := by
  intro h
  have h' : (Algebra.denote (.app (.app .j .s) .k) : Observation.Behavior) = Algebra.denote .k := by
    change (Algebra.denote .s : Observation.Behavior) ⊔ Algebra.denote .k = Algebra.denote .k
    rw [h, sup_idem]
  exact denote_k_ne_join_s_k h'.symm

/-- Every term denoting `S ⊔ K` has at least 3 leaves, so `J S K` is a minimal-leafCount
representative of `S ⊔ K`. -/
theorem minLeafCount_join_s_k :
    minLeafCount (Algebra.denote (.app (.app .j .s) .k)) = 3 := by
  apply le_antisymm
  · exact minLeafCount_le (t := .app (.app .j .s) .k) rfl
  · obtain ⟨t, ht, hL⟩ := exists_minLeafCount_rep
      ⟨.app (.app .j .s) .k, rfl⟩
    rw [← hL]
    by_contra! hlt
    have hprobe (u : Term)
        (hval : CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
          (CombinatoryAlgebra.app (Algebra.denote u : Observation.Behavior) ⊥) TOP) ⊥) ⊥ = TOP) :
        (Algebra.denote u : Observation.Behavior) ≠ Algebra.denote (.app (.app .j .s) .k) := by
      intro heq
      have := (congrArg (fun f : Observation.Behavior =>
        CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
          (CombinatoryAlgebra.app f ⊥) TOP) ⊥) ⊥) heq).symm.trans hval
      rw [denote_join_s_k_probe1] at this
      exact Observation.Behavior.bot_ne_top this
    cases t with
    | s => exact denote_s_ne_join_s_k ht
    | k => exact denote_k_ne_join_s_k ht
    | j =>
      refine hprobe .j ?_ ht
      simp only [beh_app_j, bot_sup_eq, beh_app_top]
    | app f x =>
      cases f with
      | s =>
        cases x with
        | s =>
          refine hprobe (.app .s .s) ?_ ht
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .s) (Algebra.denote .s))
              ⊥) TOP) ⊥) ⊥ = TOP
          simp only [beh_app_s, beh_app_bot, beh_app_top]
        | k =>
          refine hprobe (.app .s .k) ?_ ht
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .s) (Algebra.denote .k))
              ⊥) TOP) ⊥) ⊥ = TOP
          simp only [beh_app_s, beh_app_k, beh_app_top]
        | j =>
          refine hprobe (.app .s .j) ?_ ht
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .s) (Algebra.denote .j))
              ⊥) TOP) ⊥) ⊥ = TOP
          simp only [beh_app_s, beh_app_j, top_sup_eq, beh_app_top]
        | app x1 x2 =>
          have h1 := x1.leafCount_pos; have h2 := x2.leafCount_pos
          simp only [Term.leafCount_app, Term.leafCount_s] at hlt; omega
      | k =>
        cases x with
        | s =>
          refine hprobe (.app .k .s) ?_ ht
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .k) (Algebra.denote .s))
              ⊥) TOP) ⊥) ⊥ = TOP
          simp only [beh_app_k, beh_app_s, beh_app_top]
        | k =>
          refine hprobe (.app .k .k) ?_ ht
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .k) (Algebra.denote .k))
              ⊥) TOP) ⊥) ⊥ = TOP
          simp only [beh_app_k, beh_app_top]
        | j =>
          refine hprobe (.app .k .j) ?_ ht
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .k) (Algebra.denote .j))
              ⊥) TOP) ⊥) ⊥ = TOP
          simp only [beh_app_k, beh_app_j, top_sup_eq, beh_app_top]
        | app x1 x2 =>
          have h1 := x1.leafCount_pos; have h2 := x2.leafCount_pos
          simp only [Term.leafCount_app, Term.leafCount_k] at hlt; omega
      | j =>
        cases x with
        | s =>
          refine hprobe (.app .j .s) ?_ ht
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .j) (Algebra.denote .s))
              ⊥) TOP) ⊥) ⊥ = TOP
          simp only [beh_app_j, sup_bot_eq, beh_app_s, beh_app_top]
        | k =>
          refine hprobe (.app .j .k) ?_ ht
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .j) (Algebra.denote .k))
              ⊥) TOP) ⊥) ⊥ = TOP
          simp only [beh_app_j, sup_bot_eq, beh_app_k, beh_app_top]
        | j =>
          refine hprobe (.app .j .j) ?_ ht
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (CombinatoryAlgebra.app (Algebra.denote .j) (Algebra.denote .j))
              ⊥) TOP) ⊥) ⊥ = TOP
          simp only [beh_app_j, sup_bot_eq, beh_app_top]
        | app x1 x2 =>
          have h1 := x1.leafCount_pos; have h2 := x2.leafCount_pos
          simp only [Term.leafCount_app, Term.leafCount_j] at hlt; omega
      | app f1 f2 =>
        have h1 := f1.leafCount_pos; have h2 := f2.leafCount_pos; have h3 := x.leafCount_pos
        simp only [Term.leafCount_app] at hlt; omega

/-- **Cold-limit separation from pure `K`-wrapping:** For every `β ≥ log 12`,
the fiber degeneracy of `S ⊔ K` satisfies `R_β(S ⊔ K) ≥ 2 * (1 - δ_β)^(-3) ≥ 2`,
persisting uniformly as `β → ∞` even though `(1 - δ_β)^(-3) → 1`. -/
theorem fiberDegeneracy_join_s_k_ge_two {β : ℝ} (hβ : Real.log 12 ≤ β) :
    2 * (1 - (uniformSizeGrammar β).delta) ^ (-3 : ℤ) ≤
      (uniformSizeGrammar β).fiberDegeneracy (Algebra.denote (.app (.app .j .s) .k)) ∧
    2 ≤ (uniformSizeGrammar β).fiberDegeneracy (Algebra.denote (.app (.app .j .s) .k)) := by
  have hcrit := uniformSizeGrammar_critical_of_ge_log_twelve hβ
  have hwt : (uniformSizeGrammar β).weight (.app (.app .j .s) .k) =
      (uniformSizeGrammar β).maxFiberWeight (Algebra.denote (.app (.app .j .s) .k)) := by
    rw [uniformSizeGrammar_weight, uniformSizeGrammar_maxFiberWeight hβ ⟨_, rfl⟩,
      minLeafCount_join_s_k]
    rfl
  have hasym : (Term.app (.app .j .s) .k).asymJCount = 1 := by
    simp [Term.asymJCount, Term.asymJFlag, denote_s_ne_k]
  have h1 := (uniformSizeGrammar β).fiberDegeneracy_ge_asymJ_neutral hcrit rfl hwt
  have h2 := (uniformSizeGrammar β).fiberDegeneracy_ge_two_pow_asymJCount hcrit rfl hwt
  rw [hasym, pow_one] at h1 h2
  exact ⟨by simpa [Term.leafCount, Term.appCount] using h1, h2⟩

end GrammarWeights

/-! ### 4. High-complexity classes with exponential same-weight right-core multiplicity -/

namespace BitstringAntichain

/-- Apply a list of behavior arguments from left to right. -/
def applyArgs : Observation.Behavior → List Observation.Behavior → Observation.Behavior
  | f, [] => f
  | f, x :: xs => applyArgs (CombinatoryAlgebra.app f x) xs

theorem applyArgs_bot (xs : List Observation.Behavior) : applyArgs ⊥ xs = ⊥ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change applyArgs (Observation.Behavior.app ⊥ x) xs = ⊥
    rw [Observation.Behavior.bot_apply, ih]

theorem applyArgs_sup (f g : Observation.Behavior) (xs : List Observation.Behavior) :
    applyArgs (f ⊔ g) xs = applyArgs f xs ⊔ applyArgs g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    change applyArgs (Observation.Behavior.app (f ⊔ g) x) xs = _
    rw [Observation.Behavior.sup_app, ih]
    rfl

theorem applyArgs_finset_sup {ι : Type*} (S : Finset ι) (f : ι → Observation.Behavior)
    (xs : List Observation.Behavior) :
    applyArgs (S.sup f) xs = S.sup (fun i => applyArgs (f i) xs) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact applyArgs_bot xs
  | @insert a S ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, applyArgs_sup, ih]

/-- Raw SKJ encoding of a bitstring as a nested Church-pair path from `TOP` with `BOT` off-path. -/
def bitTermRaw : List Bool → Term
  | [] => .top
  | true :: bs => .app (.app .pair (bitTermRaw bs)) .bottom
  | false :: bs => .app (.app .pair .bottom) (bitTermRaw bs)

/-- Right-core SKJ encoding of a bitstring. -/
def bitTerm (bs : List Bool) : Term := (Term.rightCoreEquiv (bitTermRaw bs)).1.1

theorem bitTerm_isRightCore (bs : List Bool) : (bitTerm bs).IsRightCore :=
  (Term.rightCoreEquiv (bitTermRaw bs)).1.2

theorem bitTerm_denote (bs : List Bool) :
    (Algebra.denote (bitTerm bs) : Observation.Behavior) = Algebra.denote (bitTermRaw bs) := by
  have h := Term.rightCoreEquiv.left_inv (bitTermRaw bs)
  have hd := Term.applyFullRightWrappers_denote (bitTerm bs) (Term.rightCoreEquiv (bitTermRaw bs)).2
  have h1 : Term.applyFullRightWrappers (bitTerm bs) (Term.rightCoreEquiv (bitTermRaw bs)).2 =
      bitTermRaw bs := h
  rw [h1] at hd
  exact hd.symm

theorem bitTermRaw_leafCount (bs : List Bool) :
    (bitTermRaw bs).leafCount =
      Term.top.leafCount + bs.length * (Term.pair.leafCount + Term.bottom.leafCount) := by
  induction bs with
  | nil => simp [bitTermRaw]
  | cons b bs ih =>
    cases b <;>
    · simp only [bitTermRaw, Term.leafCount_app, List.length_cons, ih]
      ring

theorem rightCore_leafCount_le (t : Term) : (Term.rightCoreEquiv t).1.1.leafCount ≤ t.leafCount := by
  have h := Term.leafCount_applyFullRightWrappers (Term.rightCoreEquiv t).1.1 (Term.rightCoreEquiv t).2
  have hinv : Term.applyFullRightWrappers (Term.rightCoreEquiv t).1.1 (Term.rightCoreEquiv t).2 = t :=
    Term.rightCoreEquiv.left_inv t
  rw [hinv] at h
  have hsum_nn : ∀ (f : List Term → ℝ) (_hf : ∀ u, 0 ≤ f u) {m : ℕ} (v : Term.ListTuple m),
      0 ≤ Term.ListTuple.sum f v := by
    intro f hf m v
    induction v with
    | nil => exact le_rfl
    | cons x xs ih => exact add_nonneg (hf x) ih
  have h1 := hsum_nn (fun us => (us.length : ℝ)) (fun _ => Nat.cast_nonneg _)
    (Term.fullRightWrappersEquiv (Term.rightCoreEquiv t).1.1 (Term.rightCoreEquiv t).2)
  have h2 := hsum_nn (fun us => (Term.listDeadLeaves us : ℝ)) (fun _ => Nat.cast_nonneg _)
    (Term.fullRightWrappersEquiv (Term.rightCoreEquiv t).1.1 (Term.rightCoreEquiv t).2)
  have hreal : ((Term.rightCoreEquiv t).1.1.leafCount : ℝ) ≤ (t.leafCount : ℝ) := by linarith
  exact_mod_cast hreal

theorem bitTerm_leafCount_le (bs : List Bool) :
    (bitTerm bs).leafCount ≤
      Term.top.leafCount + bs.length * (Term.pair.leafCount + Term.bottom.leafCount) :=
  (rightCore_leafCount_le (bitTermRaw bs)).trans_eq (bitTermRaw_leafCount bs)

/-- Projection selector for a single bit (`true ↦ K`, `false ↦ K I`). -/
def bitSelect : Bool → Observation.Behavior
  | true => Algebra.denote .k
  | false => Algebra.denote (.app .k .identity)

/-- Probe argument list testing for exact equality with a bitstring `cs`. -/
def bitProbe (cs : List Bool) : List Observation.Behavior := cs.map bitSelect

private theorem beh_app_pair (r t f : Observation.Behavior) :
    CombinatoryAlgebra.app (CombinatoryAlgebra.app (CombinatoryAlgebra.app
      (Algebra.denote .pair : Observation.Behavior) r) t) f =
      CombinatoryAlgebra.app (CombinatoryAlgebra.app f r) t :=
  Algebra.pair_apply r t f

theorem applyArgs_bitTermRaw (bs cs : List Bool) (hlen : bs.length = cs.length) :
    applyArgs (Algebra.denote (bitTermRaw bs)) (bitProbe cs) = if bs = cs then TOP else ⊥ := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil =>
      simp [bitTermRaw, bitProbe, applyArgs, Observation.Behavior.denote_top]
    | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hlen' : bs.length = cs.length := Nat.succ.inj hlen
      cases b <;> cases c
      · -- false, false
        have hstep : CombinatoryAlgebra.app (Algebra.denote (bitTermRaw (false :: bs)))
            (bitSelect false) = Algebra.denote (bitTermRaw bs) := by
          simp only [bitTermRaw, bitSelect]
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (Algebra.denote .pair) (Algebra.denote .bottom))
            (Algebra.denote (bitTermRaw bs))) (Algebra.denote (.app .k .identity)) = _
          rw [beh_app_pair]
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app CombinatoryAlgebra.k (Algebra.denote .identity))
            (Algebra.denote .bottom)) (Algebra.denote (bitTermRaw bs)) = _
          rw [CombinatoryAlgebra.app_k]
          exact Algebra.identity_apply _
        change applyArgs (CombinatoryAlgebra.app (Algebra.denote (bitTermRaw (false :: bs)))
          (bitSelect false)) (bitProbe cs) = _
        rw [hstep, ih cs hlen']
        simp
      · -- false, true
        have hstep : CombinatoryAlgebra.app (Algebra.denote (bitTermRaw (false :: bs)))
            (bitSelect true) = ⊥ := by
          simp only [bitTermRaw, bitSelect]
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (Algebra.denote .pair) (Algebra.denote .bottom))
            (Algebra.denote (bitTermRaw bs))) (Algebra.denote .k) = ⊥
          rw [beh_app_pair]
          exact (CombinatoryAlgebra.app_k _ _).trans Observation.Behavior.denote_bottom
        simp only [bitProbe, List.map_cons, applyArgs, hstep, applyArgs_bot, List.cons.injEq,
          Bool.false_eq_true, false_and, ↓reduceIte]
      · -- true, false
        have hstep : CombinatoryAlgebra.app (Algebra.denote (bitTermRaw (true :: bs)))
            (bitSelect false) = ⊥ := by
          simp only [bitTermRaw, bitSelect]
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (Algebra.denote .pair) (Algebra.denote (bitTermRaw bs)))
            (Algebra.denote .bottom)) (Algebra.denote (.app .k .identity)) = ⊥
          rw [beh_app_pair]
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app CombinatoryAlgebra.k (Algebra.denote .identity))
            (Algebra.denote (bitTermRaw bs))) (Algebra.denote .bottom) = ⊥
          rw [CombinatoryAlgebra.app_k]
          exact (Algebra.identity_apply _).trans Observation.Behavior.denote_bottom
        simp only [bitProbe, List.map_cons, applyArgs, hstep, applyArgs_bot, List.cons.injEq,
          Bool.true_eq_false, false_and, ↓reduceIte]
      · -- true, true
        have hstep : CombinatoryAlgebra.app (Algebra.denote (bitTermRaw (true :: bs)))
            (bitSelect true) = Algebra.denote (bitTermRaw bs) := by
          simp only [bitTermRaw, bitSelect]
          change CombinatoryAlgebra.app (CombinatoryAlgebra.app
            (CombinatoryAlgebra.app (Algebra.denote .pair) (Algebra.denote (bitTermRaw bs)))
            (Algebra.denote .bottom)) (Algebra.denote .k) = _
          rw [beh_app_pair]
          exact CombinatoryAlgebra.app_k _ _
        change applyArgs (CombinatoryAlgebra.app (Algebra.denote (bitTermRaw (true :: bs)))
          (bitSelect true)) (bitProbe cs) = _
        rw [hstep, ih cs hlen']
        simp

/-- Distinct subsets of `{0, 1}^d` yield distinct joins of bitstring behaviors. -/
theorem finset_sup_bitTerm_injective (d : ℕ) :
    Function.Injective (fun S : Finset (Fin d → Bool) =>
      S.sup (fun b => (Algebra.denote (bitTerm (List.ofFn b)) : Observation.Behavior))) := by
  classical
  intro S₁ S₂ heq
  ext c
  have hprobe := congrArg (fun f => applyArgs f (bitProbe (List.ofFn c))) heq
  rw [applyArgs_finset_sup, applyArgs_finset_sup] at hprobe
  have heval (S : Finset (Fin d → Bool)) :
      S.sup (fun b => applyArgs (Algebra.denote (bitTerm (List.ofFn b))) (bitProbe (List.ofFn c))) =
        if c ∈ S then TOP else ⊥ := by
    have hpt (b : Fin d → Bool) :
        applyArgs (Algebra.denote (bitTerm (List.ofFn b))) (bitProbe (List.ofFn c)) =
          if b = c then TOP else ⊥ := by
      rw [bitTerm_denote, applyArgs_bitTermRaw _ _ (by simp)]
      have hiff : List.ofFn b = List.ofFn c ↔ b = c :=
        ⟨fun h => List.ofFn_injective h, fun h => h ▸ rfl⟩
      simp [hiff]
    simp_rw [hpt]
    by_cases hc : c ∈ S
    · simp only [hc, ite_true]
      refine le_antisymm le_top ?_
      have hle := Finset.le_sup (f := fun b => if b = c then TOP else ⊥) hc
      simpa using hle
    · simp only [hc, ite_false]
      refine le_antisymm ?_ bot_le
      refine Finset.sup_le fun b hb => ?_
      have hne : b ≠ c := fun h => hc (h ▸ hb)
      simp [hne]
  rw [heval S₁, heval S₂] at hprobe
  by_cases h1 : c ∈ S₁ <;> by_cases h2 : c ∈ S₂ <;> simp [h1, h2] at hprobe ⊢

theorem bitTerm_injective (d : ℕ) :
    Function.Injective (fun b : Fin d → Bool => bitTerm (List.ofFn b)) := by
  intro b₁ b₂ heq
  have hden : (Algebra.denote (bitTerm (List.ofFn b₁)) : Observation.Behavior) =
      Algebra.denote (bitTerm (List.ofFn b₂)) := congrArg Algebra.denote heq
  have hsing : ({b₁} : Finset (Fin d → Bool)).sup (fun b =>
      (Algebra.denote (bitTerm (List.ofFn b)) : Observation.Behavior)) =
      ({b₂} : Finset (Fin d → Bool)).sup (fun b =>
      (Algebra.denote (bitTerm (List.ofFn b)) : Observation.Behavior)) := by
    simpa using hden
  exact Finset.singleton_injective (finset_sup_bitTerm_injective d hsing)

/-- Right-associated `J`-chain of a nonempty list of terms. -/
def joinList : Term → List Term → Term
  | t0, [] => t0
  | t0, t1 :: ts => .app (.app .j t0) (joinList t1 ts)

theorem joinList_isRightCore (t0 : Term) (ts : List Term)
    (ht0 : t0.IsRightCore) (hts : ∀ t ∈ ts, t.IsRightCore) :
    (joinList t0 ts).IsRightCore := by
  induction ts generalizing t0 with
  | nil => exact ht0
  | cons t1 ts ih =>
    have hrest : (joinList t1 ts).IsRightCore :=
      ih t1 (hts t1 (List.mem_cons_self ..)) (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    refine ⟨by simp [joinList, Term.IsOuterKWrap], ?_⟩
    exact ⟨⟨trivial, ht0.1, ht0.2⟩, hrest.1, hrest.2⟩

theorem joinList_denote (t0 : Term) (ts : List Term) :
    (Algebra.denote (joinList t0 ts) : Observation.Behavior) =
      (t0 :: ts).foldr (fun t acc => (Algebra.denote t : Observation.Behavior) ⊔ acc) ⊥ := by
  induction ts generalizing t0 with
  | nil => simp [joinList]
  | cons t1 ts ih =>
    change (Algebra.denote t0 : Observation.Behavior) ⊔ Algebra.denote (joinList t1 ts) = _
    rw [ih t1]
    rfl

theorem joinList_leafCount (t0 : Term) (ts : List Term) :
    (joinList t0 ts).leafCount = ts.length + ((t0 :: ts).map Term.leafCount).sum := by
  induction ts generalizing t0 with
  | nil => simp [joinList]
  | cons t1 ts ih =>
    simp only [joinList, Term.leafCount_app, Term.leafCount_j, ih t1, List.length_cons,
      List.map_cons, List.sum_cons]
    omega

theorem joinList_weight (G : GrammarWeights) (t0 : Term) (ts : List Term) :
    G.weight (joinList t0 ts) =
      (G.app ^ 2 * G.j) ^ ts.length * ((t0 :: ts).map G.weight).prod := by
  induction ts generalizing t0 with
  | nil => simp [joinList]
  | cons t1 ts ih =>
    simp only [joinList, GrammarWeights.weight, ih t1, List.length_cons, List.map_cons,
      List.prod_cons, pow_succ]
    ring

theorem joinList_injective_of_length_eq :
    ∀ {t0 u0 : Term} {ts us : List Term},
      ts.length = us.length → joinList t0 ts = joinList u0 us → t0 = u0 ∧ ts = us
  | t0, u0, [], [], _, h => ⟨h, rfl⟩
  | _, _, [], _ :: _, hlen, _ => by simp at hlen
  | _, _, _ :: _, [], hlen, _ => by simp at hlen
  | t0, u0, t1 :: ts, u1 :: us, hlen, h => by
    simp only [joinList, Term.app.injEq, true_and] at h
    obtain ⟨h1, hrest⟩ := joinList_injective_of_length_eq (Nat.succ.inj hlen) h.2
    exact ⟨h.1, congrArg₂ List.cons h1 hrest⟩

/-- Build the right-associated `J`-chain of a tuple `a : Fin (n + 1) → Term` permuted by `π`. -/
def joinChain {n : ℕ} (a : Fin (n + 1) → Term) (π : Equiv.Perm (Fin (n + 1))) : Term :=
  joinList (a (π 0)) (List.ofFn fun i : Fin n => a (π i.succ))

private theorem ofFn_succ_eq {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    f 0 :: List.ofFn (fun i : Fin n => f i.succ) = List.ofFn f :=
  (List.ofFn_succ (f := f)).symm

theorem joinChain_isRightCore {n : ℕ} {a : Fin (n + 1) → Term}
    (ha : ∀ i, (a i).IsRightCore) (π : Equiv.Perm (Fin (n + 1))) :
    (joinChain a π).IsRightCore :=
  joinList_isRightCore _ _ (ha _) (fun _ ht => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact ha _)

theorem joinChain_denote {n : ℕ} (a : Fin (n + 1) → Term) (π : Equiv.Perm (Fin (n + 1))) :
    (Algebra.denote (joinChain a π) : Observation.Behavior) =
      Finset.univ.sup (fun i => (Algebra.denote (a i) : Observation.Behavior)) := by
  unfold joinChain
  rw [joinList_denote, ofFn_succ_eq (fun i => a (π i))]
  have hfold : ∀ (l : List (Fin (n + 1))),
      (l.map fun i => a (π i)).foldr
        (fun t acc => (Algebra.denote t : Observation.Behavior) ⊔ acc) ⊥ =
      l.toFinset.sup (fun i => (Algebra.denote (a (π i)) : Observation.Behavior)) := by
    intro l
    induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.foldr_cons, List.toFinset_cons, Finset.sup_insert, ih]
  have hmap : List.ofFn (fun i : Fin (n + 1) => a (π i)) =
      (List.finRange (n + 1)).map (fun i => a (π i)) := by
    rw [List.ofFn_eq_map]
  rw [hmap, hfold]
  have htofin : (List.finRange (n + 1)).toFinset = Finset.univ := by
    ext i; simp
  rw [htofin]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun j => (Algebra.denote (a j) : Observation.Behavior))
        (Finset.mem_univ (π i))
  · refine Finset.sup_le fun j _ => ?_
    have h := Finset.le_sup (f := fun i => (Algebra.denote (a (π i)) : Observation.Behavior))
      (Finset.mem_univ (π.symm j))
    simpa using h

theorem joinChain_leafCount {n : ℕ} (a : Fin (n + 1) → Term) (π : Equiv.Perm (Fin (n + 1))) :
    (joinChain a π).leafCount = n + ∑ i : Fin (n + 1), (a i).leafCount := by
  unfold joinChain
  rw [joinList_leafCount, List.length_ofFn, ofFn_succ_eq (fun i => a (π i))]
  congr 1
  rw [List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp π (fun i => (a i).leafCount)

theorem joinChain_weight (G : GrammarWeights) {n : ℕ} (a : Fin (n + 1) → Term)
    (π : Equiv.Perm (Fin (n + 1))) :
    G.weight (joinChain a π) = (G.app ^ 2 * G.j) ^ n * ∏ i : Fin (n + 1), G.weight (a i) := by
  unfold joinChain
  rw [joinList_weight, List.length_ofFn, ofFn_succ_eq (fun i => a (π i))]
  congr 1
  rw [List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp π (fun i => G.weight (a i))

theorem joinChain_injective {n : ℕ} {a : Fin (n + 1) → Term} (hinj : Function.Injective a) :
    Function.Injective (joinChain a) := by
  intro π₁ π₂ heq
  obtain ⟨h0, hrest⟩ := joinList_injective_of_length_eq (by simp) heq
  have hlist : List.ofFn (fun i : Fin (n + 1) => a (π₁ i)) =
      List.ofFn (fun i : Fin (n + 1) => a (π₂ i)) := by
    rw [← ofFn_succ_eq, ← ofFn_succ_eq, h0, hrest]
  have hfun := List.ofFn_injective hlist
  ext i
  exact congrArg Fin.val (hinj (congrFun hfun i))

/-- Count bound: strictly fewer than `12^M` raw SKJ terms have leaf count `< M`. -/
theorem card_terms_leafCount_lt (M : ℕ) :
    ((Term.depthTerms M).filter (fun t => t.leafCount < M)).card < 12 ^ M := by
  let G₀ := GrammarWeights.uniformSizeGrammar (Real.log 12)
  have hcrit : 4 * G₀.app * G₀.leafWeight ≤ 1 :=
    GrammarWeights.uniformSizeGrammar_critical_of_ge_log_twelve le_rfl
  let F := (Term.depthTerms M).filter (fun t => t.leafCount < M)
  have hsum_le : ∑ t ∈ F, G₀.weight t ≤ G₀.totalWeight :=
    (G₀.summable_weight hcrit).sum_le_tsum F (fun t _ => (G₀.weight_pos t).le)
  have hZ : G₀.totalWeight ≤ 1 / 2 :=
    GrammarWeights.uniformSizeGrammar_totalWeight_le_half le_rfl
  have hterm_ge : ∀ t ∈ F, ((12 : ℝ) ^ M)⁻¹ ≤ G₀.weight t := by
    intro t ht
    have hlt : t.leafCount < M := (Finset.mem_filter.mp ht).2
    rw [GrammarWeights.uniformSizeGrammar_weight]
    have h12 : Real.exp (-Real.log 12 * (t.leafCount : ℝ)) = ((12 : ℝ) ^ t.leafCount)⁻¹ := by
      rw [show -Real.log 12 * (t.leafCount : ℝ) = -((t.leafCount : ℝ) * Real.log 12) by ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 12)]
    rw [h12]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hlt.le)
  have hcard_le : (F.card : ℝ) * ((12 : ℝ) ^ M)⁻¹ ≤ 1 / 2 := by
    calc
      (F.card : ℝ) * ((12 : ℝ) ^ M)⁻¹
          = ∑ _t ∈ F, ((12 : ℝ) ^ M)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ F, G₀.weight t := Finset.sum_le_sum hterm_ge
      _ ≤ G₀.totalWeight := hsum_le
      _ ≤ 1 / 2 := hZ
  have hlt_real : (F.card : ℝ) < (12 : ℝ) ^ M := by
    have h12_pos : (0 : ℝ) < (12 : ℝ) ^ M := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcard_le h12_pos.le
    rw [mul_assoc, inv_mul_cancel₀ h12_pos.ne', mul_one] at hmul
    linarith
  exact_mod_cast hlt_real

private theorem choose_pow_two_ge (k : ℕ) :
    2 ^ (k * 2 ^ k) ≤ (2 ^ (2 * k)).choose (2 ^ k) := by
  have hle : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : ∀ m r : ℕ, r ≤ m → (m / r) ^ r ≤ m.choose r := by
    intro m r hrm
    induction r generalizing m with
    | zero => simp
    | succ r ih =>
      cases r with
      | zero => simp
      | succ r' =>
        have hr_pos : 0 < r' + 2 := Nat.succ_pos _
        have hstep : (m / (r' + 2)) * ((m - 1).choose (r' + 1)) ≤ m.choose (r' + 2) := by
          have hid := Nat.add_one_mul_choose_eq (m - 1) (r' + 1)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hid
          have hmul : (r' + 2) * ((m / (r' + 2)) * (m - 1).choose (r' + 1)) ≤
              (r' + 2) * m.choose (r' + 2) := by
            calc
              (r' + 2) * ((m / (r' + 2)) * (m - 1).choose (r' + 1))
                  = ((r' + 2) * (m / (r' + 2))) * (m - 1).choose (r' + 1) := by ring
              _ ≤ m * (m - 1).choose (r' + 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_div_le m (r' + 2))
              _ = m.choose (r' + 2) * (r' + 2) := hid
              _ = (r' + 2) * m.choose (r' + 2) := by ring
          exact Nat.le_of_mul_le_mul_left hmul hr_pos
        have hmono : m / (r' + 2) ≤ (m - 1) / (r' + 1) := by
          rw [Nat.le_div_iff_mul_le (Nat.succ_pos r')]
          have hdiv := Nat.mul_div_le m (r' + 2)
          have h1' : 1 ≤ m / (r' + 2) := Nat.div_pos hrm hr_pos
          have hm1 : 1 ≤ m := by omega
          zify [hm1] at hdiv h1' ⊢
          nlinarith
        have hih := ih (m - 1) (by omega)
        calc
          (m / (r' + 2)) ^ (r' + 2) = (m / (r' + 2)) * (m / (r' + 2)) ^ (r' + 1) := by rw [pow_succ']
          _ ≤ (m / (r' + 2)) * ((m - 1) / (r' + 1)) ^ (r' + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmono _)
          _ ≤ (m / (r' + 2)) * (m - 1).choose (r' + 1) := Nat.mul_le_mul_left _ hih
          _ ≤ m.choose (r' + 2) := hstep
  have hdiv : 2 ^ (2 * k) / 2 ^ k = 2 ^ k := by
    rw [show 2 * k = k + k by omega, pow_add, Nat.mul_div_cancel _ (by positivity)]
  have hres := h1 (2 ^ (2 * k)) (2 ^ k) hle
  rw [hdiv, ← pow_mul] at hres
  exact hres

private theorem factorial_two_pow_ge (k : ℕ) (hk : 1 ≤ k) :
    2 ^ ((k - 1) * 2 ^ (k - 1)) ≤ (2 ^ k).factorial := by
  have hsplit : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', pow_succ, mul_two]
  have hgen : ∀ a b : ℕ, a ^ b ≤ (a + b).factorial := by
    intro a b
    induction b with
    | zero => simpa using Nat.succ_le_of_lt (Nat.factorial_pos a)
    | succ b ih =>
      rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ]
      calc
        a ^ b * a ≤ (a + b).factorial * a := Nat.mul_le_mul_right a ih
        _ ≤ (a + b).factorial * (a + b + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (a + b + 1) * (a + b).factorial := by ring
  have h := hgen (2 ^ (k - 1)) (2 ^ (k - 1))
  rw [← hsplit, ← pow_mul] at h
  exact h

private theorem term_depth_le_appCount : ∀ t : Term, t.depth ≤ t.appCount
  | .s | .k | .j => le_rfl
  | .app f x => by
    have hf := term_depth_le_appCount f
    have hx := term_depth_le_appCount x
    simp only [Term.depth, Term.appCount]
    omega

/-- **High-complexity classes with exponential same-weight right-core multiplicity:**
Let `C = 1 + 2 * (Term.pair.leafCount + Term.bottom.leafCount) + Term.top.leafCount`.
For every `k ≥ 2`, there exists a represented behavior `c : RepresentedBehavior`,
a leaf count `L ≤ C * k * 2^k`, and a finite set `S : Finset Term` of right-core
representatives of `c` such that:
1. `k * 2^k / 4 ≤ minLeafCount c.1` (unbounded minimal leaf count),
2. every `r ∈ S` is `IsRightCore`, denotes `c.1`, and has leaf count `L`,
3. all `r ∈ S` share the exact same weight `G.weight r` for every `G : GrammarWeights`,
4. `(2^k).factorial ≤ S.card` (and `2^((k - 1) * 2^(k - 1)) ≤ S.card`),
   which grows exponentially in `minLeafCount c.1` and in `L`. -/
theorem exists_highComplexity_exp_rightCore_multiplicity (k : ℕ) (hk : 2 ≤ k) :
    let C := 1 + 2 * (Term.pair.leafCount + Term.bottom.leafCount) + Term.top.leafCount
    ∃ (c : RepresentedBehavior) (L : ℕ) (S : Finset Term),
      k * 2 ^ k / 4 ≤ minLeafCount c.1 ∧
      L ≤ C * k * 2 ^ k ∧
      (∀ r ∈ S, r.IsRightCore ∧ (Algebra.denote r : Observation.Behavior) = c.1 ∧
        r.leafCount = L) ∧
      (∀ (G : GrammarWeights) {r₁ r₂ : Term}, r₁ ∈ S → r₂ ∈ S → G.weight r₁ = G.weight r₂) ∧
      (2 ^ k).factorial ≤ S.card ∧
      2 ^ ((k - 1) * 2 ^ (k - 1)) ≤ S.card := by
  classical
  let d := 2 * k
  let n := 2 ^ k
  let M := k * 2 ^ k / 4
  let smallTerms : Finset Term := (Term.depthTerms M).filter (fun t => t.leafCount < M)
  let smallBeh : Finset Observation.Behavior := smallTerms.image (Algebra.denote : Term → Observation.Behavior)
  have hsmall_lt : smallBeh.card < 12 ^ M :=
    (Finset.card_image_le).trans_lt (card_terms_leafCount_lt M)
  have h12_le : 12 ^ M ≤ (2 ^ d).choose n :=
    (Nat.pow_le_pow_left (by norm_num) M).trans <|
      (by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul] : 16 ^ M = 2 ^ (4 * M)).le.trans <|
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le (k * 2 ^ k) 4)).trans
          (choose_pow_two_ge k)
  let subsets : Finset (Finset (Fin d → Bool)) := Finset.powersetCard n Finset.univ
  have hcard_sub : subsets.card = (2 ^ d).choose n := by
    simp [subsets, Finset.card_powersetCard, Fintype.card_bool, Fintype.card_fin]
  have hexists : ∃ A ∈ subsets,
      A.sup (fun b => (Algebra.denote (bitTerm (List.ofFn b)) : Observation.Behavior)) ∉ smallBeh := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card_of_injOn
      (f := fun A : Finset (Fin d → Bool) =>
        A.sup (fun b => (Algebra.denote (bitTerm (List.ofFn b)) : Observation.Behavior)))
      (fun A hA => hall A hA)
      (fun A₁ _ A₂ _ h => finset_sup_bitTerm_injective d h)
    rw [hcard_sub] at hle
    omega
  obtain ⟨A, hA_mem, hA_not_small⟩ := hexists
  have hA_card : A.card = n := (Finset.mem_powersetCard.mp hA_mem).2
  have hn_pos : 0 < n := by positivity
  let n' := n - 1
  have hn_eq : n' + 1 = n := Nat.sub_add_cancel hn_pos
  have hequiv : Fin (n' + 1) ≃ A :=
    (Fintype.equivOfCardEq (by simp [hn_eq, hA_card])).symm
  let a : Fin (n' + 1) → Term := fun i => bitTerm (List.ofFn (hequiv i).1)
  have ha_rc : ∀ i, (a i).IsRightCore := fun i => bitTerm_isRightCore _
  have ha_inj : Function.Injective a := fun i j hij =>
    hequiv.injective (Subtype.ext (bitTerm_injective d hij))
  let cVal : Observation.Behavior :=
    A.sup (fun b => (Algebra.denote (bitTerm (List.ofFn b)) : Observation.Behavior))
  have hden_eq : Finset.univ.sup (fun i : Fin (n' + 1) =>
      (Algebra.denote (a i) : Observation.Behavior)) = cVal := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun b => (Algebra.denote (bitTerm (List.ofFn b)) : Observation.Behavior))
          (hequiv i).2
    · refine Finset.sup_le fun b hb => ?_
      have h := Finset.le_sup (f := fun i => (Algebra.denote (a i) : Observation.Behavior))
        (Finset.mem_univ (hequiv.symm ⟨b, hb⟩))
      simpa [a] using h
  let c : RepresentedBehavior := ⟨cVal, ⟨joinChain a 1, by rw [joinChain_denote, hden_eq]⟩⟩
  let S : Finset Term := Finset.univ.image (joinChain a)
  let L : ℕ := n' + ∑ i : Fin (n' + 1), (a i).leafCount
  have hmin : M ≤ minLeafCount c.1 := by
    obtain ⟨t, ht, hL⟩ := exists_minLeafCount_rep c.2
    rw [← hL]
    by_contra! hlt
    have hdepth : t.depth ≤ M := (term_depth_le_appCount t).trans (by unfold Term.leafCount at hlt; omega)
    have hmem : t ∈ smallTerms := Finset.mem_filter.mpr ⟨Term.mem_depthTerms.mpr hdepth, hlt⟩
    exact hA_not_small (Finset.mem_image.mpr ⟨t, hmem, ht⟩)
  have hL_bound : L ≤ (1 + 2 * (Term.pair.leafCount + Term.bottom.leafCount) + Term.top.leafCount) *
      k * 2 ^ k := by
    have hsum_le : ∑ i : Fin (n' + 1), (a i).leafCount ≤
        (n' + 1) * (Term.top.leafCount + d * (Term.pair.leafCount + Term.bottom.leafCount)) := by
      calc
        ∑ i : Fin (n' + 1), (a i).leafCount
            ≤ ∑ _i : Fin (n' + 1),
                (Term.top.leafCount + d * (Term.pair.leafCount + Term.bottom.leafCount)) :=
              Finset.sum_le_sum fun i _ => by
                simpa [a, List.length_ofFn] using bitTerm_leafCount_le (List.ofFn (hequiv i).1)
        _ = (n' + 1) * (Term.top.leafCount + d * (Term.pair.leafCount + Term.bottom.leafCount)) := by
              simp
    have hsum_le' : ∑ i : Fin (n' + 1), (a i).leafCount ≤
        n * (Term.top.leafCount + d * (Term.pair.leafCount + Term.bottom.leafCount)) :=
      hsum_le.trans_eq (congrArg (· * _) hn_eq)
    have h1 : L ≤ n + n * (Term.top.leafCount + (2 * k) * (Term.pair.leafCount + Term.bottom.leafCount)) := by
      dsimp only [L, d] at hsum_le' ⊢
      omega
    have hk1 : 1 ≤ k := by omega
    calc
      L ≤ n + n * (Term.top.leafCount + 2 * k * (Term.pair.leafCount + Term.bottom.leafCount)) := h1
      _ ≤ n * k + n * (Term.top.leafCount * k + 2 * k * (Term.pair.leafCount + Term.bottom.leafCount)) := by
            have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n (by omega)
            have htk : Term.top.leafCount ≤ Term.top.leafCount * k :=
              Nat.le_mul_of_pos_right _ (by omega)
            nlinarith
      _ = (1 + 2 * (Term.pair.leafCount + Term.bottom.leafCount) + Term.top.leafCount) * k * 2 ^ k := by
            dsimp only [n]; ring
  have hS_card : S.card = n.factorial := by
    rw [Finset.card_image_of_injective _ (joinChain_injective ha_inj), Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, hn_eq]
  refine ⟨c, L, S, hmin, hL_bound, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨joinChain_isRightCore ha_rc π, (joinChain_denote a π).trans hden_eq,
      joinChain_leafCount a π⟩
  · intro G r₁ r₂ hr₁ hr₂
    obtain ⟨π₁, _, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨π₂, _, rfl⟩ := Finset.mem_image.mp hr₂
    rw [joinChain_weight, joinChain_weight]
  · exact hS_card.ge
  · exact (factorial_two_pow_ge k (by omega)).trans hS_card.ge

end BitstringAntichain

end Hstar.Diffusion
