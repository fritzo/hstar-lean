module

public import Hstar.Oracle.HornCalculus
import Hstar.Oracle.CompletedOrder

/-! # Purely algebraic Horn derivation of Ackermann totality and width benchmark

Constructs an explicit finite derivation `ackTotalityProof` in the `<= 3`-variable
Horn calculus `HornCalculus.lean` proving totality of the pure SKJ Ackermann
combinator `ackFix` from three 1-step unfolding axioms (with zero `Acc` or
`WellFounded` induction in Lean), establishes `ackFix_total_from_horn` via
`HProof.sound`, and mechanically measures the exact proof width (distinct
intermediate predicate E-classes) and step count by `rfl`.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.HornCalc

open Hstar.Observation.Completion
open Hstar.ClosedLambda Hstar.TestingLogic Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num)
open Restricted

local notation "I" => embed (Algebra.denote Term.identity)

/-! ## Syntactic Ackermann Horn theory (3 ground axioms) -/

abbrev natProdTy : HType := .prod .nat .nat

/-- Atomic predicate symbol `0` denoting totality of `ackFix` on `Nat × Nat`. -/
def ackTotPred : HPred natProdTy := .atom 0 natProdTy

/-- Morphism `(m, n) ↦ (m + 1, n)`. -/
def stepFstMor : HMor natProdTy natProdTy := .prodL .succ

/-- Morphism `(m, n) ↦ (m, n + 1)`. -/
def stepSndMor : HMor natProdTy natProdTy := .prodR .succ

/-- Morphism `(m, n) ↦ (m, 1)`. -/
def toOneMor : HMor natProdTy natProdTy := .prodR (.constNat .nat 1)

def ackZeroRow : HPred natProdTy := .pull (.fst .nat .nat) .zero
def ackZeroCol : HPred natProdTy := .pull (.snd .nat .nat) .zero
def ackNextRow : HPred natProdTy := .pull stepFstMor ackTotPred
def ackRowAll : HPred .nat := .forallFst ackTotPred
def ackRowAllPull : HPred natProdTy := .pull (.fst .nat .nat) ackRowAll

/-- The 3 ground 1-step Ackermann unfolding axioms:
1. `(0, n)` is total: `pullFst zero ≤ ackTot`.
2. `(m + 1, 0)` reduces to `(m, 1)`: `(pullSnd zero ∧ pull toOne ackTot) ≤ pull stepFst ackTot`.
3. `(m + 1, n + 1)` reduces to `(m, ack(m + 1, n))`:
   `(pullFst (∀_{π₁} ackTot) ∧ pull stepFst ackTot) ≤ pull stepSnd (pull stepFst ackTot)`. -/
def ackTheory : Theory :=
  [ ⟨natProdTy, (ackZeroRow, ackTotPred)⟩
  , ⟨natProdTy, (.and ackZeroCol (.pull toOneMor ackTotPred), ackNextRow)⟩
  , ⟨natProdTy, (.and ackRowAllPull ackNextRow, .pull stepSndMor ackNextRow)⟩
  ]

theorem mem_ax1 : ⟨natProdTy, (ackZeroRow, ackTotPred)⟩ ∈ ackTheory :=
  List.mem_cons_self
theorem mem_ax2 : ⟨natProdTy, (.and ackZeroCol (.pull toOneMor ackTotPred), ackNextRow)⟩ ∈ ackTheory :=
  List.mem_cons_of_mem _ List.mem_cons_self
theorem mem_ax3 : ⟨natProdTy, (.and ackRowAllPull ackNextRow, .pull stepSndMor ackNextRow)⟩ ∈ ackTheory :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-! ## Finite syntactic Horn derivation of `top ≤ ackTot` -/

/-- Explicit finite syntactic derivation of Ackermann totality in the `<= 3`-variable
Horn calculus `HProof`. Uses `HProof.natLexInduct` (derived purely from lattice laws,
`S ⊣ Impl`, `π₁* ⊣ ∀_{π₁}`, Beck-Chevalley, and single-coordinate Peano induction). -/
def ackTotalityProof : HProof ackTheory (.top natProdTy) ackTotPred :=
  let hFstToOne : (HMor.comp (.fst .nat .nat) toOneMor).fn = (HMor.fst .nat .nat).fn := by
    funext ⟨m, n⟩; rfl
  let hU_le_toOneQ : HProof ackTheory ackRowAllPull (.pull toOneMor ackTotPred) :=
    .trans
      (.trans (.pullMorEq hFstToOne.symm ackRowAll) (.pullCompR toOneMor (.fst .nat .nat) ackRowAll))
      (.pullMono toOneMor (.forallCounit ackTotPred))
  let hStepZero : HProof ackTheory (.and ackZeroCol ackRowAllPull) ackNextRow :=
    .trans (.andMono (.refl ackZeroCol) hU_le_toOneQ) (.ax mem_ax2)
  HProof.natLexInduct ackTotPred (.ax mem_ax1) hStepZero (.ax mem_ax3)

/-- Exact rule-application count of the syntactic Ackermann totality derivation. -/
theorem ackTotalityProof_steps : ackTotalityProof.steps = 54 := rfl

/-- Exact proof width (number of distinct syntactic predicate E-classes) of the
Ackermann totality derivation in the `<= 3`-variable Horn calculus. -/
theorem ackTotalityProof_width : ackTotalityProof.width = 29 := rfl

/-! ## Semantic validation of the 3 ground axioms (ZERO `Acc` / `WellFounded` induction!) -/

/-- Semantic totality predicate of `ackFix` on `ℕ × ℕ`. -/
def AckTotalProp (p : ℕ × ℕ) : Prop :=
  ∃ k : ℕ, app ackFix (embed (Algebra.pair (num p.1) (num p.2))) = embed (num k)

/-- Semantic environment interpreting symbol `0` as `AckTotalProp` on `Nat × Nat`. -/
def ackEnv : SemEnv where
  prop sym A :=
    match A with
    | .prod .nat .nat => if sym = 0 then AckTotalProp else fun _ => False
    | _ => fun _ => False
  cls sym A :=
    match A with
    | .prod .nat .nat =>
      if sym = 0 then
        app (embed (classifyEnum (DiscreteTestable.prod DiscreteTestable.nat DiscreteTestable.nat)))
          (domStates (DiscreteTestable.prod DiscreteTestable.nat DiscreteTestable.nat).toTestable
            AckTotalProp)
      else botClass (HType.prod .nat .nat).testable
    | A => botClass A.testable
  valid sym A := by
    cases A with
    | nat => exact classifies_botClass DiscreteTestable.nat
    | prod A₁ A₂ =>
      cases A₁ with
      | prod _ _ => exact classifies_botClass _
      | nat =>
        cases A₂ with
        | prod _ _ => exact classifies_botClass _
        | nat =>
          dsimp only
          split_ifs
          · exact classifies_domStates _ AckTotalProp
          · exact classifies_botClass _
  relProp _ _ _ _ := False
  relTrans _ A := transOfRel A.testable (fun _ _ => False)
  relValid _ A := representsTrans_transOfRel A.testable (fun _ _ => False)

private theorem ackFix_unfold_pair (m n : ℕ) :
    app ackFix (embed (Algebra.pair (num m) (num n))) =
      app (app (embed ackStep) (embed (Algebra.pair (num m) (num n))))
        (table natLexFilter ackFix (embed (Algebra.pair (num m) (num n)))) := by
  have hd := classifies_testOn (Testable.prod Testable.nat Testable.nat)
  have hpair : (Testable.prod Testable.nat Testable.nat).encode (m, n) =
      Algebra.pair (num m) (num n) := by
    change Algebra.pair (numeral m) (numeral n) = Algebra.pair (num m) (num n)
    rw [Reach.numeral_eq, Reach.numeral_eq]
  unfold ackFix
  conv_lhs => rw [unfold_fix]
  rw [op_apply]
  have hg := hd.guard_apply_encode (embed ackStep) (x := (m, n)) trivial
  rw [hpair] at hg
  rw [hg]

private theorem ackLex_step (a' b' a b : ℕ)
    (h : lexRel (fun i n : ℕ => n = i + 1) (fun i n : ℕ => n = i + 1) (a', b') (a, b)) :
    app (app natLexFilter (embed (Algebra.pair (num a') (num b'))))
      (embed (Algebra.pair (num a) (num b))) = I := by
  have hpair (x y : ℕ) : (Testable.prod Testable.nat Testable.nat).encode (x, y) =
      Algebra.pair (num x) (num y) := by
    change Algebra.pair (numeral x) (numeral y) = Algebra.pair (num x) (num y)
    rw [Reach.numeral_eq, Reach.numeral_eq]
  have hr := filterRel_encode representsRel_natLex (a', b') (a, b)
  rw [ite_eq_left h, hpair, hpair] at hr
  exact hr

/-- The 3 ground Ackermann axioms hold in `Completion` by 1-step unfolding alone
(no `Acc` or `WellFounded` induction!). -/
theorem ackModels : Models ackEnv ackTheory := by
  intro e he
  simp only [ackTheory, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · -- Axiom 1: `(0, n)` is total in 1 unfolding step.
    rw [← (ackZeroRow.classifies ackEnv).le_iff (ackTotPred.classifies ackEnv)]
    rintro ⟨m, n⟩ hm
    change m = 0 at hm
    subst hm
    refine ⟨n + 1, ?_⟩
    rw [ackFix_unfold_pair, ackStep_zero]
  · -- Axiom 2: `(m + 1, 0)` reduces to `(m, 1)` in 1 unfolding step.
    rw [← ((HPred.and ackZeroCol (.pull toOneMor ackTotPred)).classifies ackEnv).le_iff
      (ackNextRow.classifies ackEnv)]
    rintro ⟨m, n⟩ ⟨hn, ⟨k, hk⟩⟩
    change n = 0 at hn
    subst hn
    change ∃ k, app ackFix (embed (Algebra.pair (num (m + 1)) (num 0))) = embed (num k)
    change app ackFix (embed (Algebra.pair (num m) (num 1))) = embed (num k) at hk
    refine ⟨k, ?_⟩
    rw [ackFix_unfold_pair, ackStep_succ_zero, table_apply, ackLex_step m 1 (m + 1) 0 (.inl rfl),
      identity_apply]
    exact hk
  · -- Axiom 3: `(m + 1, n + 1)` reduces to `(m, ack(m + 1, n))` in 1 unfolding step.
    rw [← ((HPred.and ackRowAllPull ackNextRow).classifies ackEnv).le_iff
      ((HPred.pull stepSndMor ackNextRow).classifies ackEnv)]
    rintro ⟨m, n⟩ ⟨hall, ⟨k, hk⟩⟩
    obtain ⟨v, hv⟩ := hall k
    change ∃ v, app ackFix (embed (Algebra.pair (num (m + 1)) (num (n + 1)))) = embed (num v)
    change app ackFix (embed (Algebra.pair (num (m + 1)) (num n))) = embed (num k) at hk
    change app ackFix (embed (Algebra.pair (num m) (num k))) = embed (num v) at hv
    refine ⟨v, ?_⟩
    rw [ackFix_unfold_pair, ackStep_succ_succ]
    have hinner : app (table natLexFilter ackFix
        (embed (Algebra.pair (num (m + 1)) (num (n + 1)))))
        (embed (Algebra.pair (num (m + 1)) (num n))) = embed (num k) := by
      rw [table_apply, ackLex_step (m + 1) n (m + 1) (n + 1) (.inr ⟨rfl, rfl⟩), identity_apply]
      exact hk
    rw [hinner]
    have hp : pair (embed (num m)) (embed (num k)) = embed (Algebra.pair (num m) (num k)) := by
      rw [pair, app_embed, app_embed]; rfl
    rw [hp, table_apply, ackLex_step m k (m + 1) (n + 1) (.inl rfl), identity_apply]
    exact hv

/-- **Ackermann Totality via Horn Saturation Soundness:**
Every pair `(num m, num n)` evaluates under `ackFix` to a finite Scott numeral
`num k`, proved directly by applying `HProof.sound` to the finite syntactic
derivation `ackTotalityProof` (zero Lean `Acc` induction!). -/
theorem ackFix_total_from_horn (m n : ℕ) :
    ∃ k : ℕ, app ackFix (embed (Algebra.pair (num m) (num n))) = embed (num k) := by
  have hsem := ackTotalityProof.sound ackModels
  have hprop := (((HPred.top natProdTy).classifies ackEnv).le_iff
    (ackTotPred.classifies ackEnv)).mpr hsem
  exact hprop (m, n) trivial

end Hstar.Observation.Completion.HornCalc
