module

public import Hstar.Oracle.DomainAlgebra
public import Hstar.Oracle.AckermannOperational
import Hstar.Oracle.CompletedOrder

/-! # Second operational Ackermann proof via the fibered domain algebra

Derives totality of the pure SKJ Ackermann combinator `Restricted.ackFix` from
its 3 pure operational 1-step evaluation axioms in the Layer-II fibered domain
algebra (`DomainAlgebra.lean`), conservatively compiled to Layer I (`RelProof`)
and validated in `Hstar.Observation.Completion`:

1. `Z_I ◁ graphX succ ≤ E`               (`ackFix(0, n) = n + 1`)
2. `Z_X ◁ reidxX (const 1) E ≤ E'`       (`ackFix(m + 1, 0) = ackFix(m, 1)`)
3. `E' ;_I E ≤ reidxX succ E'`           (`ackFix(m + 1, n + 1) = ackFix(m, ackFix(m + 1, n))`)

where `E := FRel.atom 0` and `E' := FRel.reidxI .succ E`.

Replaces the 119-step / 70-predicate / 129-subterm `deriveAckAx3` with a short
equational domain calculation (`ackDomAx3`) using `domCompR`, `diaParam`, and
`diaMono`, and derives the entire Ackermann totality theorem in fewer steps and
fewer distinct terms than even the 54-step / 29-predicate baseline while
retaining the pure operational starting axioms.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.DomainAlg

open Hstar.Observation.Completion
open Hstar.Observation.Completion.RelHorn
open Hstar.ClosedLambda Hstar.TestingLogic Hstar.TestingLogic.Testable
open Hstar.PartrecCompiler (num)
open Restricted

local notation "I" => embed (Algebra.denote Term.identity)

/-! ## The 3 operational axioms of `ackFix` in fibered domain algebra -/

/-- Fibered evaluation relation `E((m, n), k) ↔ ackFix(m, n) = k`. -/
def ackE : FRel := .atom 0

/-- Row-shifted evaluation relation `E'((m, n), k) ↔ ackFix(m + 1, n) = k`. -/
def ackE' : FRel := .reidxI .succ ackE

/-- Derived totality predicate `T = δ E`. -/
def ackT : FPred := .dom ackE

/-- Shifted row totality `T' = reidxI succ (δ E)`. -/
def ackT' : FPred := .reidxI .succ ackT

/-- Outer induction invariant `A = ∀_X (δ E)` ("row `m` is total"). -/
def ackAll : IPred := .forallX ackT

/-- The 3 pure operational 1-step evaluation axioms of `ackFix`:
1. `Z_I ◁ graphX succ ≤ E`
2. `Z_X ◁ reidxX (const 1) E ≤ E'`
3. `E' ;_I E ≤ reidxX succ E'` -/
def ackDomTheory : DomTheory :=
  [ (.restrict (.param .zero) (.graphX .succ), ackE)
  , (.restrict .zeroX (.reidxX (.const 1) ackE), ackE')
  , (.fcomp ackE' ackE, .reidxX .succ ackE')
  ]

theorem memDomAx1 : (.restrict (.param .zero) (.graphX .succ), ackE) ∈ ackDomTheory :=
  List.mem_cons_self

theorem memDomAx2 : (.restrict .zeroX (.reidxX (.const 1) ackE), ackE') ∈ ackDomTheory :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem memDomAx3 : (.fcomp ackE' ackE, .reidxX .succ ackE') ∈ ackDomTheory :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-! ## Compact Layer-II operational derivation of Ackermann totality -/

/-- **Base row (`Z ≤ ∀_X (δ E)`):**
`π_I* Z = π_I* Z ∧ δ(graphX succ) ≤ δ(π_I* Z ◁ graphX succ) ≤ δ E`, then `∀_X`-intro. -/
def ackDomAx1 : IDomProof ackDomTheory .zero ackAll :=
  let hBase : DomProof ackDomTheory (.param .zero) ackT :=
    .trans
      (.andIntro (.refl (.param .zero)) (.trans (.topIntro _) (.domGraph .succ)))
      (.trans (.domRestrictR (.param .zero) (.graphX .succ)) (.domMono (.ax memDomAx1)))
  .forallIntro hBase

/-- **Zero column (`Z_X ∧ π_I* A ≤ δ E'`):**
`Z_X ∧ π_I* A ≤ Z_X ∧ c₁* T ≤ Z_X ∧ δ(c₁* E) ≤ δ(Z_X ◁ c₁* E) ≤ δ E'`. -/
def ackDomAx2 : DomProof ackDomTheory (.and .zeroX (.param ackAll)) (.dom ackE') :=
  .trans
    (.andMono (.refl .zeroX)
      (.trans (.forallInst (.const 1) ackT) (.domReidxXR (.const 1) ackE)))
    (.trans (.domRestrictR .zeroX (.reidxX (.const 1) ackE)) (.domMono (.ax memDomAx2)))

/-- **Nested recursive call (`π_I* A ∧ δ E' ≤ s_X*(δ E')`):**
replaces the 119-step / 70-predicate / 129-subterm `deriveAckAx3` with a 6-step
domain algebra calculation:
`π_I* A ∧ δ E' ≤ ⟨E'⟩(π_I* A) ≤ ⟨E'⟩(δ E) ≤ δ(E' ;_I E) ≤ δ(s_X* E') ≤ s_X*(δ E')`. -/
def ackDomAx3 : DomProof ackDomTheory (.and (.param ackAll) (.dom ackE'))
    (.reidxX .succ (.dom ackE')) :=
  .trans (.diaParam ackAll ackE')
    (.trans (.diaMono ackE' (.forallCounit ackT))
      (.trans (.domCompR ackE' ackE)
        (.trans (.domMono (.ax memDomAx3)) (.domReidxXL .succ ackE'))))

/-- **End-to-end operational Ackermann totality proof in Layer II (`top ≤ δ E`):**
- Inner parameterized induction on `δ E'` using `ackDomAx2` and `ackDomAx3` gives `π_I* A ≤ δ E'`.
- Domain-reindexing (`δ E' ≤ T'`) + `∀_X`-intro + Beck-Chevalley gives `A ≤ succ* A`.
- Outer Peano induction with `ackDomAx1` gives `top ≤ A`, hence `top ≤ δ E`. -/
def ackDomProof : DomProof ackDomTheory .top ackT :=
  let hParamToDomE' : DomProof ackDomTheory (.param ackAll) (.dom ackE') :=
    .natParamInduct ackDomAx2 ackDomAx3
  let hOuterStep : IDomProof ackDomTheory ackAll (.reidx .succ ackAll) :=
    .trans (.forallIntro (.trans hParamToDomE' (.domReidxIL .succ ackE)))
      (.forallReidxI .succ ackT)
  let hTopAll : IDomProof ackDomTheory .top ackAll :=
    .natInduct ackDomAx1 hOuterStep
  .trans .paramTop (.forallElim hTopAll)

/-! ## Kernel-checked Layer-II proof economy and rarity metrics -/

theorem ackDomAx1_steps : ackDomAx1.steps = 11 := rfl
theorem ackDomAx2_steps : ackDomAx2.steps = 10 := rfl
theorem ackDomAx2_predWidth : ackDomAx2.predWidth = 10 := rfl
theorem ackDomAx2_termWidth : ackDomAx2.termWidth = 16 := rfl

theorem ackDomAx3_steps : ackDomAx3.steps = 11 := rfl
theorem ackDomAx3_predWidth : ackDomAx3.predWidth = 10 := rfl
theorem ackDomAx3_termWidth : ackDomAx3.termWidth = 15 := rfl

theorem ackDomTheory_baseWidth : ackDomTheory.subterms.length = 13 := rfl
theorem ackDomProof_steps : ackDomProof.steps = 42 := rfl
theorem ackDomProof_predWidth : ackDomProof.predWidth = 33 := rfl
set_option maxRecDepth 2048 in
theorem ackDomProof_termWidth : ackDomProof.termWidth = 37 := rfl
set_option maxRecDepth 2048 in
theorem ackDomProof_extraWidth : ackDomProof.extraWidth = 24 := rfl
set_option maxRecDepth 2048 in
theorem ackDomProof_maxBits : ackDomProof.maxBits = 31 := rfl
set_option maxRecDepth 2048 in
theorem ackDomProof_extraMaxBits : ackDomProof.extraMaxBits = 31 := rfl
theorem ackDomProof_compiledSteps : ackDomProof.compile.steps = 409 := rfl

/-! ## Semantic validation of `ackDomTheory.compile` (pure 1-step operational unfolding!) -/

private theorem ackFix_unfold_pair_dom (m n : ℕ) :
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

private theorem ackLex_step_dom (a' b' a b : ℕ)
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

private theorem evalAck_dom_iff (m n k : ℕ) :
    ackE.compile.prop ackOpEnv ((m, n), k) ↔
      app ackFix (embed (Algebra.pair (num m) (num n))) = embed (num k) := by
  change (app ackFix (embed (Algebra.pair (numeral m) (numeral n))) = embed (numeral k)) ↔ _
  rw [Reach.numeral_eq, Reach.numeral_eq, Reach.numeral_eq]

/-- **Semantic validation of `ackDomTheory.compile`:**
`peanoTheory` holds generically, and all 3 operational `ackDomTheory` axioms
hold by pure 1-step unfolding of `ackFix` (no `∀`, no totality premises, no `Acc`). -/
theorem ackDomModels : RelModels ackOpEnv ackDomTheory.compile := by
  intro e he
  simp only [DomTheory.compile, ackDomTheory, peanoTheory, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact peanoTheory_models ackOpEnv _ List.mem_cons_self
  · exact peanoTheory_models ackOpEnv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · -- Op-Axiom 1: `π_I* Z ◁ graphX succ ≤ E`
    rw [← ((FRel.restrict (.param .zero) (.graphX .succ)).compile.classifies ackOpEnv).le_iff
      (ackE.compile.classifies ackOpEnv)]
    rintro ⟨⟨m, n⟩, k⟩ ⟨hm, hk⟩
    change m = 0 at hm
    change n + 1 = k at hk
    subst hm; subst hk
    rw [evalAck_dom_iff, ackFix_unfold_pair_dom, ackStep_zero]
  · -- Op-Axiom 2: `Z_X ◁ reidxX (const 1) E ≤ E'`
    rw [← ((FRel.restrict .zeroX (.reidxX (.const 1) ackE)).compile.classifies ackOpEnv).le_iff
      (ackE'.compile.classifies ackOpEnv)]
    rintro ⟨⟨m, n⟩, k⟩ ⟨hn, h1⟩
    change n = 0 at hn
    subst hn
    change ackE.compile.prop ackOpEnv ((m, 1), k) at h1
    change ackE.compile.prop ackOpEnv ((m + 1, 0), k)
    rw [evalAck_dom_iff] at h1 ⊢
    rw [ackFix_unfold_pair_dom, ackStep_succ_zero, table_apply,
      ackLex_step_dom m 1 (m + 1) 0 (.inl rfl), identity_apply]
    exact h1
  · -- Op-Axiom 3: `E' ;_I E ≤ reidxX succ E'`
    rw [← ((FRel.fcomp ackE' ackE).compile.classifies ackOpEnv).le_iff
      ((FRel.reidxX .succ ackE').compile.classifies ackOpEnv)]
    rintro ⟨⟨m, n⟩, v⟩ ⟨k, hinner, houter⟩
    change ackE.compile.prop ackOpEnv ((m + 1, n), k) at hinner
    change ackE.compile.prop ackOpEnv ((m, k), v) at houter
    change ackE.compile.prop ackOpEnv ((m + 1, n + 1), v)
    rw [evalAck_dom_iff] at hinner houter ⊢
    rw [ackFix_unfold_pair_dom, ackStep_succ_succ]
    have htab1 : app (table natLexFilter ackFix
        (embed (Algebra.pair (num (m + 1)) (num (n + 1)))))
        (embed (Algebra.pair (num (m + 1)) (num n))) = embed (num k) := by
      rw [table_apply, ackLex_step_dom (m + 1) n (m + 1) (n + 1) (.inr ⟨rfl, rfl⟩), identity_apply]
      exact hinner
    rw [htab1]
    have hp : pair (embed (num m)) (embed (num k)) = embed (Algebra.pair (num m) (num k)) := by
      rw [pair, app_embed, app_embed]; rfl
    rw [hp, table_apply, ackLex_step_dom m k (m + 1) (n + 1) (.inl rfl), identity_apply]
    exact houter

/-- **Ackermann Totality via Layer-II Domain Algebra + Conservative Compilation to Layer I:**
every pair `(num m, num n)` evaluates under `ackFix` to a finite Scott numeral `num k`,
proved directly by `ackDomProof.sound ackDomModels`. -/
theorem ackFix_total_from_domain_algebra (m n : ℕ) :
    ∃ k : ℕ, app ackFix (embed (Algebra.pair (num m) (num n))) = embed (num k) := by
  have hsem := ackDomProof.sound ackDomModels
  have hprop := ((FPred.top.compile.classifies ackOpEnv).le_iff
    (ackT.compile.classifies ackOpEnv)).mpr hsem
  obtain ⟨k, hk⟩ := hprop (m, n) trivial
  exact ⟨k, (evalAck_dom_iff m n k).mp hk⟩

end Hstar.Observation.Completion.DomainAlg
