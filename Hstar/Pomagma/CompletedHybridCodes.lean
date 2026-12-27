module

public import Hstar.Pomagma.CompletedHuffmanGame
import Hstar.Div
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedOrder

/-! # Completed axioms for the static 5-constructor hybrid Literal-Huffman code

Instantiates `Hstar.Pomagma.CompletedHuffmanGame` on the static hybrid `CodeShape`
(`QBOT`, `QTOP`, `QJOIN`, `QAPP`, and finite literal normal forms `APP INR x`)
and exports all completed-order axioms for `codes.theory` and `oracle.theory`.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedHybridCodes

open Hstar Hstar.Observation Hstar.Observation.Behavior Hstar.HuffmanCode
open Hstar.Pomagma Hstar.Pomagma.CompletedHuffmanGame
open Completion (embed app comp)

local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "F" => embed Behavior.falseSelector
local notation "BOX" => embed (Algebra.denote Term.box)
local notation "PAIR" => embed (Algebra.denote Term.pair)
local notation "INL" => embed (Algebra.denote Term.inl)
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "BOOX" => embed Behavior.rawBoox
local notation "SEMI" => embed Behavior.rawSemi

/-! ## Static hybrid `CodeShape` and constructors -/

def codeShapeL : CodeShape :=
  .sum
    (.sum
      (.bool (Bot.bot : Behavior) (Top.top : Behavior))
      (.bin (Algebra.denote .j : Behavior)))
    (.bin (Algebra.denote .identity : Behavior))

def codeShapeR : CodeShape :=
  .literal 3 Hstar.Oracle.BohmSeparation.ikfLiteralBasis

def codeShape : CodeShape := .sum codeShapeL codeShapeR

abbrev WIN : Completion := CompletedHuffmanGame.WIN codeShape
abbrev QWIN : Completion := CompletedHuffmanGame.QWIN codeShape
abbrev TESTWIN : Completion := CompletedHuffmanGame.TESTWIN codeShape
abbrev CODE : Behavior := HuffmanCode.CODE codeShape
abbrev CODES : Behavior := HuffmanCode.CODES codeShape
abbrev ENUMCODE : Behavior := HuffmanCode.enumCode codeShape
abbrev NORMALS : Behavior :=
  Hstar.Oracle.BohmSeparation.basisJoin Hstar.Oracle.BohmSeparation.ikfLiteralBasis
abbrev TESTCODE : Behavior := HuffmanCode.TESTCODE codeShape
abbrev EVAL : Behavior := HuffmanCode.eval codeShape
abbrev STEP : Behavior := CompletedHuffmanGame.step codeShape
abbrev RUN : Behavior := CompletedHuffmanGame.runCode codeShape

abbrev QBOT : Behavior := Behavior.inl (Behavior.inl (Behavior.inl (Algebra.denote .k)))
abbrev QTOP : Behavior := Behavior.inl (Behavior.inl (Behavior.inl Behavior.falseSelector))
abbrev QAPP : Behavior :=
  Algebra.comp
    (Behavior.app (Algebra.denote .b) (Algebra.denote .inl))
    (Algebra.comp (Behavior.app (Algebra.denote .b) (Algebra.denote .inr)) (Algebra.denote .pair))
abbrev QJOIN : Behavior :=
  Algebra.comp
    (Behavior.app (Algebra.denote .b) (Algebra.denote .inl))
    (Algebra.comp
      (Behavior.app (Algebra.denote .b) (Algebra.denote .inl))
      (Algebra.comp (Behavior.app (Algebra.denote .b) (Algebra.denote .inr)) (Algebra.denote .pair)))

/-- Membership in the finite literal normal-form basis for `codes.theory`. -/
def IsLiteral (x : Completion) : Prop :=
  ∃ i : Fin 3, x = embed (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i)

/-- Sub-basis `{I}` closed under `K`-lifting in `{I, K, F}` (`I, K I = F ∈ {I, K, F}`). -/
def IsSubLiteral (x : Completion) : Prop :=
  x = I

/-- Nondeterminism witnessed by a literal normal form in the finite basis for `codes.theory`. -/
def IsBasisNondet (x : Completion) : Prop :=
  ∃ i : Fin 3, app (embed (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i)) x = TOP

private theorem qapp_pure (x y : Behavior) :
    Behavior.app (Behavior.app QAPP x) y = Behavior.inl (Behavior.inr (Algebra.pair x y)) := by
  rw [Behavior.comp_apply, Behavior.comp_apply]
  have h1 := Algebra.b_apply (D := Behavior) (Algebra.denote .inl)
    (Behavior.app (Behavior.app (Algebra.denote .b) (Algebra.denote .inr))
      (Behavior.app (Algebra.denote .pair) x)) y
  have h2 := Algebra.b_apply (D := Behavior) (Algebra.denote .inr)
    (Behavior.app (Algebra.denote .pair) x) y
  exact h1.trans (congrArg Behavior.inl h2)

private theorem qjoin_pure (x y : Behavior) :
    Behavior.app (Behavior.app QJOIN x) y =
      Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair x y))) := by
  rw [Behavior.comp_apply, Behavior.comp_apply, Behavior.comp_apply]
  have h1 := Algebra.b_apply (D := Behavior) (Algebra.denote .inl)
    (Behavior.app (Behavior.app (Algebra.denote .b) (Algebra.denote .inl))
      (Behavior.app (Behavior.app (Algebra.denote .b) (Algebra.denote .inr))
        (Behavior.app (Algebra.denote .pair) x))) y
  have h2 := Algebra.b_apply (D := Behavior) (Algebra.denote .inl)
    (Behavior.app (Behavior.app (Algebra.denote .b) (Algebra.denote .inr))
      (Behavior.app (Algebra.denote .pair) x)) y
  have h3 := Algebra.b_apply (D := Behavior) (Algebra.denote .inr)
    (Behavior.app (Algebra.denote .pair) x) y
  exact h1.trans (congrArg Behavior.inl (h2.trans (congrArg Behavior.inl h3)))

/-! ## Constructor definitions and `codes.theory` laws -/

theorem qbot_eq : embed QBOT = app INL (app INL (app INL K)) := by
  simp only [Completion.app_embed]; rfl

theorem qtop_eq : embed QTOP = app INL (app INL (app INL F)) := by
  simp only [Completion.app_embed]; rfl

theorem qapp_apply (x y : Completion) :
    app (app (embed QAPP) x) y = app INL (app INR (app (app PAIR x) y)) := by
  approximate_completion
  exact qapp_pure _ _

theorem qjoin_apply (x y : Completion) :
    app (app (embed QJOIN) x) y = app INL (app INL (app INR (app (app PAIR x) y))) := by
  approximate_completion
  exact qjoin_pure _ _

theorem fixes_v_code : app (embed (Algebra.denote .closure)) (embed CODE) = embed CODE :=
  CompletedHuffmanGame.fixes_v_code codeShapeL codeShapeR
theorem code_bot : app (embed CODE) BOT = BOT :=
  CompletedHuffmanGame.code_bot codeShapeL codeShapeR
theorem code_join_inl_inr (x y : Completion) : app (embed CODE) (app INL x ⊔ app INR y) = TOP :=
  CompletedHuffmanGame.code_join_inl_inr' codeShapeL codeShapeR x y

theorem testcode_bot : app (embed TESTCODE) BOT = BOT :=
  CompletedHuffmanGame.testcode_bot codeShapeL codeShapeR
theorem testcode_top : app (embed TESTCODE) TOP = TOP :=
  CompletedHuffmanGame.testcode_top codeShapeL codeShapeR
theorem testcode_code (x : Completion) :
    app (embed TESTCODE) (app (embed CODE) x) = app (embed TESTCODE) x :=
  CompletedHuffmanGame.testcode_code codeShapeL codeShapeR x
theorem semi_testcode (x : Completion) : app SEMI (app (embed TESTCODE) x) = app (embed TESTCODE) x :=
  CompletedHuffmanGame.semi_testcode codeShapeL codeShapeR x

private theorem c_app (f x y : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (Algebra.denote .c) f) x) y =
      Behavior.app (Behavior.app f y) x :=
  Algebra.c_apply (D := Behavior) f x y

private theorem g1_g1_k_le_sumCast :
    Behavior.app aConstructor
      (Behavior.app GenericTypes.genStep1
        (Behavior.app GenericTypes.genStep1 (Algebra.denote .k))) ≤
      sumCast := by
  have hcast := GenericTypes.castGen_genStep1 (GenericTypes.castGen_genStep1 GenericTypes.cast_ret)
  have hbot : Behavior.app (Behavior.app aConstructor
      (Behavior.app GenericTypes.genStep1
        (Behavior.app GenericTypes.genStep1 (Algebra.denote .k)))) ⊥ = ⊥ :=
    GenericTypes.castGen_strict hcast
  apply Behavior.le_of_app_le; intro x
  have hmono : Behavior.app (Behavior.app aConstructor
      (Behavior.app GenericTypes.genStep1
        (Behavior.app GenericTypes.genStep1 (Algebra.denote .k)))) x ≤
      Behavior.app (Behavior.app aConstructor
        (Behavior.app GenericTypes.genStep1
          (Behavior.app GenericTypes.genStep1 (Algebra.denote .k))))
        (Behavior.app sumCast x) :=
    Behavior.app_mono le_rfl (sumCast_extensive x)
  refine hmono.trans ?_
  rcases (sumCast_fixed_iff _).mp (sumCast_idempotent x) with
    h | ⟨a, h⟩ | ⟨a, h⟩ | h
  · rw [h]; exact le_top
  · rw [h]
    exact (GenericTypes.fixes_g1_genArrow_inl GenericTypes.contra_kb a).le
  · rw [h]
    exact (GenericTypes.fixes_genArrow_g1_inr GenericTypes.contra_kb a).le
  · rw [h, hbot]

private theorem sumCast_le_shape_sum (l r : CodeShape) (t : Behavior) :
    sumCast ≤ Behavior.app (HuffmanCode.layerOf (.sum l r)) t := by
  apply Behavior.le_of_app_le; intro x
  rw [HuffmanCode.layerOf_sum, TestingLogic.Testable.sumType]
  exact (Behavior.app_mono le_rfl (intersection_extensive _ _ x)).trans (intersection_left _ _ x)

private theorem shape_le_code (root : CodeShape) :
    HuffmanCode.shape root ≤ HuffmanCode.CODE root := by
  apply Behavior.le_of_app_le; intro x
  rw [HuffmanCode.CODE]
  exact (Behavior.app_mono le_rfl (intersection_extensive _ _ x)).trans (intersection_left _ _ x)

theorem g1_g1_k_le_code :
    app (embed aConstructor)
      (app (embed GenericTypes.genStep1)
        (app (embed GenericTypes.genStep1) K)) ≤ embed CODE := by
  simp only [Completion.app_embed, Completion.embed_le_iff]
  calc _ ≤ sumCast := g1_g1_k_le_sumCast
    _ ≤ Behavior.app (HuffmanCode.layerOf codeShape) (HuffmanCode.shape codeShape) :=
      sumCast_le_shape_sum codeShapeL codeShapeR _
    _ = HuffmanCode.shape codeShape := (HuffmanCode.shape_unfold codeShape).symm
    _ ≤ CODE := shape_le_code codeShape

theorem tran_testcode_bot_le_code :
    app (app (embed (Algebra.denote .c)) (embed TESTCODE)) BOT ≤ embed CODE := by
  simp only [Completion.app_embed, Completion.embed_le_iff]
  apply Behavior.le_of_app_le; intro x
  rw [c_app, TESTCODE, HuffmanCode.TESTCODE, Behavior.comp_apply]
  have hidem : Behavior.app CODE (Behavior.app CODE x) = Behavior.app CODE x :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent x
  exact ((HuffmanCode.cast_iff codeShape (Behavior.app CODE x)).mp hidem).2

theorem comp_inl_g1_g1_k_le_comp_code_inl :
    comp INL
      (app (embed aConstructor)
        (app (embed GenericTypes.genStep1)
          (app (embed GenericTypes.genStep1) K))) ≤ comp (embed CODE) INL := by
  simp only [Completion.app_embed, Completed.comp_embed, Completion.embed_le_iff]
  apply Behavior.le_of_app_le; intro x
  rw [Behavior.comp_apply, Behavior.comp_apply]
  have h1 : Behavior.inl (Behavior.app sumCast x) ≤
      Behavior.inl (Behavior.app (Behavior.app (HuffmanCode.layerOf codeShapeL) (HuffmanCode.shape codeShape)) x) :=
    Behavior.app_mono le_rfl (Behavior.app_mono (sumCast_le_shape_sum _ _ _) le_rfl)
  have h2 : Behavior.inl (Behavior.app (Behavior.app (HuffmanCode.layerOf codeShapeL) (HuffmanCode.shape codeShape)) x) =
      Behavior.app (TestingLogic.Testable.sumMap
        (Behavior.app (HuffmanCode.layerOf codeShapeL) (HuffmanCode.shape codeShape))
        (Behavior.app (HuffmanCode.layerOf codeShapeR) (HuffmanCode.shape codeShape)))
        (Behavior.inl x) := by
    rw [TestingLogic.Testable.sumMap_apply, Behavior.inl_apply]
    exact (Algebra.b_apply (D := Behavior) _ _ _).symm
  have h3 : Behavior.app (TestingLogic.Testable.sumMap
        (Behavior.app (HuffmanCode.layerOf codeShapeL) (HuffmanCode.shape codeShape))
        (Behavior.app (HuffmanCode.layerOf codeShapeR) (HuffmanCode.shape codeShape)))
        (Behavior.inl x) ≤
      Behavior.app (HuffmanCode.shape codeShape) (Behavior.inl x) := by
    conv_rhs => rw [HuffmanCode.shape_unfold, codeShape, HuffmanCode.layerOf_sum, TestingLogic.Testable.sumType]
    exact (Behavior.app_mono le_rfl (intersection_extensive _ _ (Behavior.inl x))).trans
      (intersection_right _ _ (Behavior.inl x))
  exact (Behavior.app_mono le_rfl (Behavior.app_mono g1_g1_k_le_sumCast le_rfl)).trans
    (h1.trans ((h2 ▸ h3).trans (Behavior.app_mono (shape_le_code codeShape) le_rfl)))

theorem inl_g1_g1_k_le_code_inl (x : Completion) :
    app INL
      (app (app (embed aConstructor)
        (app (embed GenericTypes.genStep1)
          (app (embed GenericTypes.genStep1) K))) x) ≤ app (embed CODE) (app INL x) := by
  have h := comp_inl_g1_g1_k_le_comp_code_inl
  simp only [Completion.app_embed, Completed.comp_embed, Completion.embed_le_iff] at h
  approximate_completion
  rename_i i
  have h1 := Behavior.app_mono h (le_refl (i x).val)
  rwa [Behavior.comp_apply, Behavior.comp_apply] at h1

theorem inl_inl_g1_g1_k_le_code_inl_inl (x : Completion) :
    app INL (app INL
      (app (app (embed aConstructor)
        (app (embed GenericTypes.genStep1)
          (app (embed GenericTypes.genStep1) K))) x)) ≤
      app (embed CODE) (app INL (app INL x)) := by
  approximate_completion
  rename_i i
  let z := (i x).val
  change Behavior.inl (Behavior.inl (Behavior.app (Behavior.app aConstructor
      (Behavior.app GenericTypes.genStep1
        (Behavior.app GenericTypes.genStep1 (Algebra.denote .k)))) z)) ≤
    Behavior.app CODE (Behavior.inl (Behavior.inl z))
  have h0 : Behavior.app (Behavior.app aConstructor
      (Behavior.app GenericTypes.genStep1
        (Behavior.app GenericTypes.genStep1 (Algebra.denote .k)))) z ≤
      Behavior.app (Behavior.app (HuffmanCode.layerOf
        (.sum (.bool (Bot.bot : Behavior) (Top.top : Behavior))
          (.bin (Algebra.denote .j : Behavior)))) (HuffmanCode.shape codeShape)) z :=
    Behavior.app_mono (g1_g1_k_le_sumCast.trans (sumCast_le_shape_sum _ _ _)) le_rfl
  have h1 : Behavior.inl (Behavior.app (Behavior.app (HuffmanCode.layerOf
        (.sum (.bool (Bot.bot : Behavior) (Top.top : Behavior))
          (.bin (Algebra.denote .j : Behavior)))) (HuffmanCode.shape codeShape)) z) ≤
      Behavior.app (Behavior.app (HuffmanCode.layerOf codeShapeL) (HuffmanCode.shape codeShape))
        (Behavior.inl z) := by
    have hm : Behavior.inl (Behavior.app (Behavior.app (HuffmanCode.layerOf
          (.sum (.bool (Bot.bot : Behavior) (Top.top : Behavior))
            (.bin (Algebra.denote .j : Behavior)))) (HuffmanCode.shape codeShape)) z) =
        Behavior.app (TestingLogic.Testable.sumMap
          (Behavior.app (HuffmanCode.layerOf
            (.sum (.bool (Bot.bot : Behavior) (Top.top : Behavior))
              (.bin (Algebra.denote .j : Behavior)))) (HuffmanCode.shape codeShape))
          (Behavior.app (HuffmanCode.layerOf (.bin (Algebra.denote .identity : Behavior)))
            (HuffmanCode.shape codeShape))) (Behavior.inl z) := by
      rw [TestingLogic.Testable.sumMap_apply, Behavior.inl_apply]
      exact (Algebra.b_apply (D := Behavior) _ _ _).symm
    rw [hm]
    conv_rhs => rw [codeShapeL, HuffmanCode.layerOf_sum, TestingLogic.Testable.sumType]
    exact (Behavior.app_mono le_rfl (intersection_extensive _ _ (Behavior.inl z))).trans
      (intersection_right _ _ (Behavior.inl z))
  have h2 : Behavior.inl (Behavior.app (Behavior.app (HuffmanCode.layerOf codeShapeL)
        (HuffmanCode.shape codeShape)) (Behavior.inl z)) ≤
      Behavior.app (HuffmanCode.shape codeShape) (Behavior.inl (Behavior.inl z)) := by
    have hm : Behavior.inl (Behavior.app (Behavior.app (HuffmanCode.layerOf codeShapeL)
          (HuffmanCode.shape codeShape)) (Behavior.inl z)) =
        Behavior.app (TestingLogic.Testable.sumMap
          (Behavior.app (HuffmanCode.layerOf codeShapeL) (HuffmanCode.shape codeShape))
          (Behavior.app (HuffmanCode.layerOf codeShapeR) (HuffmanCode.shape codeShape)))
          (Behavior.inl (Behavior.inl z)) := by
      rw [TestingLogic.Testable.sumMap_apply, Behavior.inl_apply]
      exact (Algebra.b_apply (D := Behavior) _ _ _).symm
    rw [hm]
    conv_rhs => rw [HuffmanCode.shape_unfold, codeShape, HuffmanCode.layerOf_sum, TestingLogic.Testable.sumType]
    exact (Behavior.app_mono le_rfl (intersection_extensive _ _ (Behavior.inl (Behavior.inl z)))).trans
      (intersection_right _ _ (Behavior.inl (Behavior.inl z)))
  exact ((Behavior.app_mono le_rfl ((Behavior.app_mono le_rfl h0).trans h1)).trans h2).trans
    (Behavior.app_mono (shape_le_code codeShape) le_rfl)

private theorem test_inl_bot_pure :
    Behavior.app (HuffmanCode.test codeShape) (Behavior.inl ⊥) = ⊥ := by
  rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
    TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
    HuffmanCode.visitOf_bot _ (HuffmanCode.test_bot _)]

private theorem test_inr_bot_pure :
    Behavior.app (HuffmanCode.test codeShape) (Behavior.inr ⊥) = ⊥ := by
  rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
    TestingLogic.Testable.branchTest_inr (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
    HuffmanCode.visitOf_bot _ (HuffmanCode.test_bot _)]

private theorem code_inl_bot_pure : Behavior.app CODE (Behavior.inl ⊥) = Behavior.inl ⊥ := by
  rw [CODE, HuffmanCode.cast_iff]
  refine ⟨?_, by rw [test_inl_bot_pure, Behavior.bot_apply]; exact _root_.bot_le⟩
  rw [HuffmanCode.shape_unfold, codeShape, HuffmanCode.layerOf_sum]
  exact (TestingLogic.Testable.sumType_fixed_iff
    (HuffmanCode.layerOf_isClosure _ _) (HuffmanCode.layerOf_isClosure _ _)).mpr
    (.inr (.inr (.inl ⟨⊥, rfl, by
      rw [codeShapeL, HuffmanCode.layerOf_sum]
      exact (TestingLogic.Testable.sumType_fixed_iff
        (HuffmanCode.layerOf_isClosure _ _) (HuffmanCode.layerOf_isClosure _ _)).mpr
        (.inr (.inl rfl))⟩)))

private theorem code_inr_bot_pure : Behavior.app CODE (Behavior.inr ⊥) = Behavior.inr ⊥ := by
  rw [CODE, HuffmanCode.cast_iff]
  refine ⟨?_, by rw [test_inr_bot_pure, Behavior.bot_apply]; exact _root_.bot_le⟩
  rw [HuffmanCode.shape_unfold, codeShape, HuffmanCode.layerOf_sum]
  exact (TestingLogic.Testable.sumType_fixed_iff
    (HuffmanCode.layerOf_isClosure _ _) (HuffmanCode.layerOf_isClosure _ _)).mpr
    (.inr (.inr (.inr ⟨⊥, rfl, by
      rw [codeShapeR, HuffmanCode.layerOf_literal]
      exact Hstar.Oracle.BohmSeparation.ikfLiteralBasis.cast_bot⟩)))

theorem code_inl_bot : app (embed CODE) (app INL BOT) = app INL BOT := by
  simp only [Completion.app_embed]
  exact congrArg embed code_inl_bot_pure

theorem code_inr_bot : app (embed CODE) (app INR BOT) = app INR BOT := by
  simp only [Completion.app_embed]
  exact congrArg embed code_inr_bot_pure

theorem testcode_inl_bot : app (embed TESTCODE) (app INL BOT) = BOT := by
  simp only [Completion.app_embed]
  congr 1
  change Behavior.app (HuffmanCode.TESTCODE codeShape) (Behavior.inl ⊥) = ⊥
  rw [HuffmanCode.TESTCODE, Behavior.comp_apply, code_inl_bot_pure, test_inl_bot_pure]

theorem testcode_inr_bot : app (embed TESTCODE) (app INR BOT) = BOT := by
  simp only [Completion.app_embed]
  congr 1
  change Behavior.app (HuffmanCode.TESTCODE codeShape) (Behavior.inr ⊥) = ⊥
  rw [HuffmanCode.TESTCODE, Behavior.comp_apply, code_inr_bot_pure, test_inr_bot_pure]

private theorem eval_unfold_tran_pure :
    EVAL = Behavior.app (Behavior.app (Algebra.denote .c)
      (Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .identity))
        (Algebra.comp EVAL (Algebra.denote .inl))))
      (Algebra.denote .identity) := by
  have heL : Algebra.comp EVAL (Algebra.denote .inl) =
      Behavior.app (HuffmanCode.evalOf codeShapeL) EVAL := by
    apply Behavior.ext; intro y
    rw [Behavior.comp_apply, EVAL, HuffmanCode.eval_unfold]
    change Behavior.app (Behavior.app (HuffmanCode.evalOf (.sum codeShapeL codeShapeR)) EVAL)
        (Behavior.inl y) = _
    rw [HuffmanCode.evalOf_sum, Behavior.inl_apply]
  apply Behavior.ext; intro x
  rw [c_app, c_app, Behavior.identity_apply, heL, EVAL, HuffmanCode.eval_unfold]
  change Behavior.app (Behavior.app (HuffmanCode.evalOf (.sum codeShapeL codeShapeR)) EVAL) x = _
  rw [HuffmanCode.evalOf_sum]
  have heR : Behavior.app (HuffmanCode.evalOf codeShapeR) EVAL = Algebra.denote .identity := by
    apply Behavior.ext; intro y
    rw [codeShapeR, HuffmanCode.evalOf_literal, Behavior.identity_apply]
  rw [heR]

theorem eval_unfold_tran :
    embed EVAL =
      app (app (embed (Algebra.denote .c))
        (app (app (embed (Algebra.denote .c)) I)
          (comp (embed EVAL) INL))) I := by
  simp only [Completion.app_embed, Completed.comp_embed]
  exact congrArg embed eval_unfold_tran_pure

theorem eval_apply (x : Completion) :
    app (embed EVAL) x = app (app x (comp (embed EVAL) INL)) I := by
  approximate_completion
  conv_lhs => rw [eval_unfold_tran_pure]
  rw [c_app, c_app, Behavior.identity_apply]

private theorem eval_comp_inl_eq :
    Algebra.comp EVAL (Algebra.denote .inl) =
      Behavior.app (HuffmanCode.evalOf codeShapeL) EVAL := by
  apply Behavior.ext; intro y
  rw [Behavior.comp_apply, EVAL, HuffmanCode.eval_unfold]
  change Behavior.app (Behavior.app (HuffmanCode.evalOf (.sum codeShapeL codeShapeR)) EVAL)
      (Behavior.inl y) = _
  rw [HuffmanCode.evalOf_sum, Behavior.inl_apply]

private theorem eval_comp_inl_inl_eq :
    Algebra.comp EVAL (Algebra.comp (Algebra.denote .inl) (Algebra.denote .inl)) =
      Behavior.app (HuffmanCode.evalOf (.sum (.bool (Bot.bot : Behavior) (Top.top : Behavior))
        (.bin (Algebra.denote .j : Behavior)))) EVAL := by
  apply Behavior.ext; intro y
  rw [Behavior.comp_apply, Behavior.comp_apply, ← Behavior.comp_apply EVAL (Algebra.denote .inl),
    eval_comp_inl_eq, codeShapeL, HuffmanCode.evalOf_sum]
  exact Behavior.inl_apply y _ _

private theorem eval_comp_inl_inr_eq :
    Algebra.comp EVAL (Algebra.comp (Algebra.denote .inl) (Algebra.denote .inr)) =
      Behavior.app (HuffmanCode.evalOf (.bin (Algebra.denote .identity : Behavior))) EVAL := by
  apply Behavior.ext; intro y
  rw [Behavior.comp_apply, Behavior.comp_apply, ← Behavior.comp_apply EVAL (Algebra.denote .inl),
    eval_comp_inl_eq, codeShapeL, HuffmanCode.evalOf_sum]
  exact Behavior.inr_apply y _ _

private theorem eval_comp_inl_inl_inl_eq :
    Algebra.comp EVAL (Algebra.comp (Algebra.denote .inl)
      (Algebra.comp (Algebra.denote .inl) (Algebra.denote .inl))) =
      Behavior.app (HuffmanCode.evalOf (.bool (Bot.bot : Behavior) (Top.top : Behavior))) EVAL := by
  apply Behavior.ext; intro y
  rw [Behavior.comp_apply, Behavior.comp_apply, Behavior.comp_apply,
    ← Behavior.comp_apply (Algebra.denote .inl) (Algebra.denote .inl),
    ← Behavior.comp_apply EVAL (Algebra.comp (Algebra.denote .inl) (Algebra.denote .inl)),
    eval_comp_inl_inl_eq, HuffmanCode.evalOf_sum]
  exact Behavior.inl_apply y _ _

private theorem eval_comp_inl_inl_inr_eq :
    Algebra.comp EVAL (Algebra.comp (Algebra.denote .inl)
      (Algebra.comp (Algebra.denote .inl) (Algebra.denote .inr))) =
      Behavior.app (HuffmanCode.evalOf (.bin (Algebra.denote .j : Behavior))) EVAL := by
  apply Behavior.ext; intro y
  rw [Behavior.comp_apply, Behavior.comp_apply, Behavior.comp_apply,
    ← Behavior.comp_apply (Algebra.denote .inl) (Algebra.denote .inl),
    ← Behavior.comp_apply EVAL (Algebra.comp (Algebra.denote .inl) (Algebra.denote .inl)),
    eval_comp_inl_inl_eq, HuffmanCode.evalOf_sum]
  exact Behavior.inr_apply y _ _

theorem eval_inl_apply (x : Completion) :
    app (embed EVAL) (app INL x) =
      app (app x (comp (embed EVAL) (comp INL INL))) (comp (embed EVAL) (comp INL INR)) := by
  approximate_completion
  rw [← Behavior.comp_apply EVAL (Algebra.denote .inl), eval_comp_inl_eq,
    eval_comp_inl_inl_eq, eval_comp_inl_inr_eq, codeShapeL, HuffmanCode.evalOf_sum]

theorem eval_inl_inl_apply (x : Completion) :
    app (embed EVAL) (app INL (app INL x)) =
      app (app x (comp (embed EVAL) (comp INL (comp INL INL))))
        (comp (embed EVAL) (comp INL (comp INL INR))) := by
  approximate_completion
  rw [← Behavior.comp_apply (Algebra.denote .inl) (Algebra.denote .inl),
    ← Behavior.comp_apply EVAL (Algebra.comp (Algebra.denote .inl) (Algebra.denote .inl)),
    eval_comp_inl_inl_eq, eval_comp_inl_inl_inl_eq, eval_comp_inl_inl_inr_eq,
    HuffmanCode.evalOf_sum]

theorem eval_inl_inr_apply (x : Completion) :
    app (embed EVAL) (app INL (app INR x)) =
      app (app (embed EVAL) (app x K)) (app (embed EVAL) (app x F)) := by
  approximate_completion
  rw [← Behavior.comp_apply (Algebra.denote .inl) (Algebra.denote .inr),
    ← Behavior.comp_apply EVAL (Algebra.comp (Algebra.denote .inl) (Algebra.denote .inr)),
    eval_comp_inl_inr_eq, HuffmanCode.evalOf_bin, Behavior.identity_apply]

theorem eval_inl_inl_inr_apply (x : Completion) :
    app (embed EVAL) (app INL (app INL (app INR x))) =
      app (embed EVAL) (app x K) ⊔ app (embed EVAL) (app x F) := by
  approximate_completion
  rw [← Behavior.comp_apply (Algebra.denote .inl) (Algebra.denote .inr),
    ← Behavior.comp_apply (Algebra.denote .inl) (Algebra.comp (Algebra.denote .inl) (Algebra.denote .inr)),
    ← Behavior.comp_apply EVAL, eval_comp_inl_inl_inr_eq, HuffmanCode.evalOf_bin, Behavior.j_apply]

theorem eval_inl_inl_inl_apply (x : Completion) :
    app (embed EVAL) (app INL (app INL (app INL x))) = app (app x BOT) TOP := by
  approximate_completion
  rw [← Behavior.comp_apply (Algebra.denote .inl) (Algebra.denote .inl),
    ← Behavior.comp_apply EVAL, eval_comp_inl_inl_eq, HuffmanCode.evalOf_sum]
  exact (Behavior.inl_apply _ _ _).trans (HuffmanCode.evalOf_bool _ _ _ _)

private theorem sumCast_le_code : sumCast ≤ CODE := by
  calc sumCast ≤ Behavior.app (HuffmanCode.layerOf codeShape) (HuffmanCode.shape codeShape) :=
        sumCast_le_shape_sum codeShapeL codeShapeR _
    _ = HuffmanCode.shape codeShape := (HuffmanCode.shape_unfold codeShape).symm
    _ ≤ CODE := shape_le_code codeShape

private theorem not_inr_bot_le_inl_top : ¬ Behavior.inr (⊥ : Behavior) ≤ Behavior.inl Top.top := by
  intro h
  have h1 := Behavior.app_mono (Behavior.app_mono h (le_refl (Behavior.app (Algebra.denote .k) ⊥)))
    (le_refl (Top.top : Behavior))
  rw [Behavior.inr_apply, Behavior.inl_apply, Behavior.top_apply, Behavior.k_apply] at h1
  exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm

private theorem not_inl_bot_le_inr_top : ¬ Behavior.inl (⊥ : Behavior) ≤ Behavior.inr Top.top := by
  intro h
  have h1 := Behavior.app_mono (Behavior.app_mono h (le_refl (Top.top : Behavior)))
    (le_refl (Behavior.app (Algebra.denote .k) ⊥))
  rw [Behavior.inl_apply, Behavior.inr_apply, Behavior.top_apply, Behavior.k_apply] at h1
  exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm

private theorem inl_reconstruct_le_code_pure {b : Behavior}
    (hl : Behavior.inl ⊥ ≤ b) (hu : b ≤ Behavior.inl Top.top) :
    Behavior.inl (Behavior.app (Behavior.app b (Algebra.denote .identity)) Top.top) ≤
      Behavior.app CODE b := by
  have hp_le : Behavior.app sumCast b ≤ Behavior.inl Top.top :=
    (Behavior.app_mono le_rfl hu).trans_eq (sumCast_inl Top.top)
  have hp_ge : Behavior.inl ⊥ ≤ Behavior.app sumCast b := hl.trans (sumCast_extensive b)
  rcases (sumCast_fixed_iff _).mp (sumCast_idempotent b) with h | ⟨a, h⟩ | ⟨a, h⟩ | h
  · rw [h] at hp_le
    exact False.elim (not_inr_bot_le_inl_top (le_top.trans hp_le))
  · have ha : Behavior.app (Behavior.app b (Algebra.denote .identity)) Top.top ≤ a := by
      have hb : b ≤ Behavior.inl a := h ▸ sumCast_extensive b
      have h1 := Behavior.app_mono (Behavior.app_mono hb (le_refl (Algebra.denote .identity)))
        (le_refl Top.top)
      rwa [Behavior.inl_apply, Behavior.identity_apply] at h1
    exact ((Behavior.app_mono le_rfl ha).trans_eq h.symm).trans
      (Behavior.app_mono sumCast_le_code le_rfl)
  · rw [h] at hp_ge
    exact False.elim (not_inl_bot_le_inr_top (hp_ge.trans (Behavior.app_mono le_rfl le_top)))
  · rw [h] at hp_ge
    exact False.elim (not_inl_bot_le_inr_top (hp_ge.trans _root_.bot_le))

private theorem inr_reconstruct_le_code_pure {b : Behavior}
    (hl : Behavior.inr ⊥ ≤ b) (hu : b ≤ Behavior.inr Top.top) :
    Behavior.inr (Behavior.app (Behavior.app b Top.top) (Algebra.denote .identity)) ≤
      Behavior.app CODE b := by
  have hp_le : Behavior.app sumCast b ≤ Behavior.inr Top.top :=
    (Behavior.app_mono le_rfl hu).trans_eq (sumCast_inr Top.top)
  have hp_ge : Behavior.inr ⊥ ≤ Behavior.app sumCast b := hl.trans (sumCast_extensive b)
  rcases (sumCast_fixed_iff _).mp (sumCast_idempotent b) with h | ⟨a, h⟩ | ⟨a, h⟩ | h
  · rw [h] at hp_le
    exact False.elim (not_inl_bot_le_inr_top (le_top.trans hp_le))
  · rw [h] at hp_ge
    exact False.elim (not_inr_bot_le_inl_top (hp_ge.trans (Behavior.app_mono le_rfl le_top)))
  · have ha : Behavior.app (Behavior.app b Top.top) (Algebra.denote .identity) ≤ a := by
      have hb : b ≤ Behavior.inr a := h ▸ sumCast_extensive b
      have h1 := Behavior.app_mono (Behavior.app_mono hb (le_refl Top.top))
        (le_refl (Algebra.denote .identity))
      rwa [Behavior.inr_apply, Behavior.identity_apply] at h1
    exact ((Behavior.app_mono le_rfl ha).trans_eq h.symm).trans
      (Behavior.app_mono sumCast_le_code le_rfl)
  · rw [h] at hp_ge
    exact False.elim (not_inr_bot_le_inl_top (hp_ge.trans _root_.bot_le))

theorem inl_reconstruct_le_code {x : Completion}
    (hl : app INL BOT ≤ x) (hu : x ≤ app INL TOP) :
    app INL (app (app x I) TOP) ≤ app (embed CODE) x := by
  have hx : x = x ⊔ app INL BOT := (sup_eq_left.mpr hl).symm
  have hu' : x ≤ embed (Behavior.inl Top.top) := by
    rw [Completion.app_embed] at hu; exact hu
  conv_rhs => rw [hx]
  approximate_completion
  rename_i i
  have hbx : (i x).val ≤ Behavior.inl Top.top :=
    (Completion.embed_le_iff _ _).mp ((i x).property.trans hu')
  have hbu : (i x).val ⊔ Behavior.inl ⊥ ≤ Behavior.inl Top.top :=
    sup_le hbx (Behavior.app_mono le_rfl _root_.bot_le)
  exact (Behavior.app_mono le_rfl
    (Behavior.app_mono (Behavior.app_mono le_sup_left le_rfl) le_rfl)).trans
    (inl_reconstruct_le_code_pure le_sup_right hbu)

theorem inr_reconstruct_le_code {x : Completion}
    (hl : app INR BOT ≤ x) (hu : x ≤ app INR TOP) :
    app INR (app (app x TOP) I) ≤ app (embed CODE) x := by
  have hx : x = x ⊔ app INR BOT := (sup_eq_left.mpr hl).symm
  have hu' : x ≤ embed (Behavior.inr Top.top) := by
    rw [Completion.app_embed] at hu; exact hu
  conv_rhs => rw [hx]
  approximate_completion
  rename_i i
  have hbx : (i x).val ≤ Behavior.inr Top.top :=
    (Completion.embed_le_iff _ _).mp ((i x).property.trans hu')
  have hbu : (i x).val ⊔ Behavior.inr ⊥ ≤ Behavior.inr Top.top :=
    sup_le hbx (Behavior.app_mono le_rfl _root_.bot_le)
  exact (Behavior.app_mono le_rfl
    (Behavior.app_mono (Behavior.app_mono le_sup_left le_rfl) le_rfl)).trans
    (inr_reconstruct_le_code_pure le_sup_right hbu)

theorem additive_eval : Completed.additive (embed EVAL) := by
  intro x y
  approximate_completion
  rw [eval_unfold_tran_pure, c_app, c_app, c_app, c_app, c_app, c_app,
    Behavior.identity_apply, Behavior.identity_apply, Behavior.identity_apply,
    Behavior.sup_app, Behavior.sup_app]

theorem eval_inr_literal (x : Completion) : app (embed EVAL) (app INR x) = x :=
  CompletedHuffmanGame.eval_inr_literal codeShapeL 3 Hstar.Oracle.BohmSeparation.ikfLiteralBasis x

private theorem ikf_encode_zero :
    Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 0 = Algebra.denote .identity := by
  apply Behavior.ext; intro x
  change Behavior.app (Oracle.PureNormal.denote Fin.elim0 (.lam (.head 0 .nil))) x = _
  rw [Oracle.PureNormal.denote_lam_apply, Oracle.PureNormal.denote_head, Behavior.identity_apply]
  rfl

theorem code_inr_literal {x : Completion} (hx : IsLiteral x) :
    app (embed CODE) (app INR x) = app INR x :=
  let ⟨i, hi⟩ := hx
  hi ▸ CompletedHuffmanGame.code_inr_literal codeShapeL 3 Hstar.Oracle.BohmSeparation.ikfLiteralBasis i

theorem testcode_inr_literal {x : Completion} (hx : IsLiteral x) :
    app (embed TESTCODE) (app INR x) = I :=
  let ⟨i, hi⟩ := hx
  hi ▸ CompletedHuffmanGame.testcode_inr_literal codeShapeL 3 Hstar.Oracle.BohmSeparation.ikfLiteralBasis i

theorem isLiteral_of_isSubLiteral {x : Completion} (hx : IsSubLiteral x) : IsLiteral x :=
  ⟨0, hx.trans (congrArg embed ikf_encode_zero).symm⟩

private def valQBot : CodeTerm codeShape :=
  .inl (.inl (.inl (.boolT (Bot.bot : Behavior) (Top.top : Behavior))))

private def valQTop : CodeTerm codeShape :=
  .inl (.inl (.inl (.boolF (Bot.bot : Behavior) (Top.top : Behavior))))

private def valQApp (t u : CodeTerm codeShape) : CodeTerm codeShape :=
  .inl (.inr (.bin (Algebra.denote .identity : Behavior) t u))

private def valQJoin (t u : CodeTerm codeShape) : CodeTerm codeShape :=
  .inl (.inl (.inr (.bin (Algebra.denote .j : Behavior) t u)))

theorem code_qbot : app (embed CODE) (embed QBOT) = embed QBOT :=
  CompletedHuffmanGame.code_val codeShapeL codeShapeR valQBot

theorem testcode_qbot : app (embed TESTCODE) (embed QBOT) = I :=
  CompletedHuffmanGame.testcode_val codeShapeL codeShapeR valQBot

theorem eval_qbot : app (embed EVAL) (embed QBOT) = BOT :=
  CompletedHuffmanGame.eval_val codeShapeL codeShapeR valQBot

theorem code_qtop : app (embed CODE) (embed QTOP) = embed QTOP :=
  CompletedHuffmanGame.code_val codeShapeL codeShapeR valQTop

theorem testcode_qtop : app (embed TESTCODE) (embed QTOP) = I :=
  CompletedHuffmanGame.testcode_val codeShapeL codeShapeR valQTop

theorem eval_qtop : app (embed EVAL) (embed QTOP) = TOP :=
  CompletedHuffmanGame.eval_val codeShapeL codeShapeR valQTop

theorem eval_qapp (x y : Completion) :
    app (embed EVAL) (app (app (embed QAPP) x) y) = app (app (embed EVAL) x) (app (embed EVAL) y) := by
  approximate_completion
  rw [qapp_pure, HuffmanCode.eval_unfold]
  simp only [codeShape, codeShapeL, HuffmanCode.evalOf_sum, HuffmanCode.evalOf_bin,
    Behavior.inl_apply, Behavior.inr_apply, Behavior.pair_k_apply, Behavior.pair_false_apply,
    Behavior.identity_apply]
  rfl

theorem code_qapp {x y : Completion}
    (hcx : app (embed CODE) x = x) (hvx : app (embed TESTCODE) x = I)
    (hcy : app (embed CODE) y = y) (hvy : app (embed TESTCODE) y = I) :
    app (embed CODE) (app (app (embed QAPP) x) y) = app (app (embed QAPP) x) y := by
  obtain ⟨t, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcx hvx
  obtain ⟨u, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcy hvy
  rw [Completion.app_embed, Completion.app_embed, qapp_pure]
  exact CompletedHuffmanGame.code_val codeShapeL codeShapeR (valQApp t u)

theorem testcode_qapp {x y : Completion}
    (hcx : app (embed CODE) x = x) (hvx : app (embed TESTCODE) x = I)
    (hcy : app (embed CODE) y = y) (hvy : app (embed TESTCODE) y = I) :
    app (embed TESTCODE) (app (app (embed QAPP) x) y) = I := by
  obtain ⟨t, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcx hvx
  obtain ⟨u, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcy hvy
  rw [Completion.app_embed, Completion.app_embed, qapp_pure]
  exact CompletedHuffmanGame.testcode_val codeShapeL codeShapeR (valQApp t u)

theorem eval_qjoin (x y : Completion) :
    app (embed EVAL) (app (app (embed QJOIN) x) y) = app (embed EVAL) x ⊔ app (embed EVAL) y := by
  approximate_completion
  rw [qjoin_pure, HuffmanCode.eval_unfold]
  simp only [codeShape, codeShapeL, HuffmanCode.evalOf_sum, HuffmanCode.evalOf_bin,
    Behavior.inl_apply, Behavior.inr_apply, Behavior.pair_k_apply, Behavior.pair_false_apply,
    Behavior.j_apply]
  rfl

theorem code_qjoin {x y : Completion}
    (hcx : app (embed CODE) x = x) (hvx : app (embed TESTCODE) x = I)
    (hcy : app (embed CODE) y = y) (hvy : app (embed TESTCODE) y = I) :
    app (embed CODE) (app (app (embed QJOIN) x) y) = app (app (embed QJOIN) x) y := by
  obtain ⟨t, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcx hvx
  obtain ⟨u, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcy hvy
  rw [Completion.app_embed, Completion.app_embed, qjoin_pure]
  exact CompletedHuffmanGame.code_val codeShapeL codeShapeR (valQJoin t u)

theorem testcode_qjoin {x y : Completion}
    (hcx : app (embed CODE) x = x) (hvx : app (embed TESTCODE) x = I)
    (hcy : app (embed CODE) y = y) (hvy : app (embed TESTCODE) y = I) :
    app (embed TESTCODE) (app (app (embed QJOIN) x) y) = I := by
  obtain ⟨t, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcx hvx
  obtain ⟨u, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcy hvy
  rw [Completion.app_embed, Completion.app_embed, qjoin_pure]
  exact CompletedHuffmanGame.testcode_val codeShapeL codeShapeR (valQJoin t u)

/-- Canonical valid code: fixed by `CODE` and accepted by `TESTCODE`. -/
def IsCode (x : Completion) : Prop :=
  app (embed CODE) x = x ∧ app (embed TESTCODE) x = I

theorem code_idem (x : Completion) :
    app (embed CODE) (app (embed CODE) x) = app (embed CODE) x := by
  approximate_completion
  exact (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _

theorem isCode_code {x : Completion} (hx : app (embed TESTCODE) x = I) :
    IsCode (app (embed CODE) x) :=
  ⟨code_idem x, (testcode_code x).trans hx⟩

theorem isCode_inr_literal {x : Completion} (hx : IsLiteral x) :
    IsCode (app INR x) :=
  ⟨code_inr_literal hx, testcode_inr_literal hx⟩

theorem isCode_qbot : IsCode (embed QBOT) :=
  ⟨code_qbot, testcode_qbot⟩

theorem isCode_qtop : IsCode (embed QTOP) :=
  ⟨code_qtop, testcode_qtop⟩

theorem isCode_qapp {x y : Completion} (hx : IsCode x) (hy : IsCode y) :
    IsCode (app (app (embed QAPP) x) y) :=
  ⟨code_qapp hx.1 hx.2 hy.1 hy.2, testcode_qapp hx.1 hx.2 hy.1 hy.2⟩

theorem isCode_qjoin {x y : Completion} (hx : IsCode x) (hy : IsCode y) :
    IsCode (app (app (embed QJOIN) x) y) :=
  ⟨code_qjoin hx.1 hx.2 hy.1 hy.2, testcode_qjoin hx.1 hx.2 hy.1 hy.2⟩

/-! ## `CODES` and `NORMALS` upper-bound laws -/

theorem le_normals_of_literal {x : Completion} (hx : IsLiteral x) : x ≤ embed NORMALS :=
  let ⟨i, hi⟩ := hx
  hi ▸ (Completion.embed_le_iff _ _).mpr
    (Hstar.Oracle.BohmSeparation.encode_le_basisJoin Hstar.Oracle.BohmSeparation.ikfLiteralBasis i)

theorem le_normals_of_subLiteral {x : Completion} (hx : IsSubLiteral x) : x ≤ embed NORMALS :=
  le_normals_of_literal (isLiteral_of_isSubLiteral hx)

theorem isCode_inr_subLiteral {x : Completion} (hx : IsSubLiteral x) : IsCode (app INR x) :=
  ⟨code_inr_literal (isLiteral_of_isSubLiteral hx),
    testcode_inr_literal (isLiteral_of_isSubLiteral hx)⟩

theorem le_codes_of_fixed_valid {x : Completion}
    (hc : app (embed CODE) x = x) (hv : app (embed TESTCODE) x = I) : x ≤ embed CODES :=
  CompletedHuffmanGame.le_codes_of_fixed_valid codeShapeL codeShapeR hc hv

theorem le_codes_of_testcode_eq_id {x : Completion} (hv : app (embed TESTCODE) x = I) :
    x ≤ embed CODES := by
  have hcx : app (embed CODE) (app (embed CODE) x) = app (embed CODE) x := by
    approximate_completion
    exact (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
  have hvx : app (embed TESTCODE) (app (embed CODE) x) = I := by
    rw [testcode_code, hv]
  have hle : x ≤ app (embed CODE) x := by
    approximate_completion
    exact (HuffmanCode.data (root := codeShape) trivial).isClosure.extensive _
  exact hle.trans (le_codes_of_fixed_valid hcx hvx)

theorem not_top_le_normals : ¬ TOP ≤ embed NORMALS := by
  rw [Completion.embed_le_iff]
  exact Hstar.Oracle.BohmSeparation.not_top_le_ikfBasisJoin

theorem not_inl_top_le_codes : ¬ app INL TOP ≤ embed CODES := by
  rw [Completion.app_embed, Completion.embed_le_iff]
  exact HuffmanCode.not_inl_top_le_CODES _ _ codeShapeR

theorem not_inr_top_le_codes : ¬ app INR TOP ≤ embed CODES := by
  rw [Completion.app_embed, Completion.embed_le_iff]
  exact HuffmanCode.not_inr_top_le_CODES codeShapeL 3 Hstar.Oracle.BohmSeparation.ikfLiteralBasis
    Hstar.Oracle.BohmSeparation.not_top_le_ikfBasisJoin

theorem code_codes_top : app (embed CODE) (embed CODES) = TOP := by
  rw [Completion.app_embed]
  exact congrArg embed (HuffmanCode.code_CODES_eq_top
    (.inl (.inl (.boolT (Bot.bot : Behavior) (Top.top : Behavior))))
    (.literal Hstar.Oracle.BohmSeparation.ikfLiteralBasis ⟨0, by decide⟩))

theorem testcode_codes_top : app (embed TESTCODE) (embed CODES) = TOP := by
  rw [Completion.app_embed]
  exact congrArg embed (HuffmanCode.testcode_CODES_eq_top
    (.inl (.inl (.boolT (Bot.bot : Behavior) (Top.top : Behavior))))
    (.literal Hstar.Oracle.BohmSeparation.ikfLiteralBasis ⟨0, by decide⟩))

theorem eval_codes_top : app (embed EVAL) (embed CODES) = TOP := by
  rw [Completion.app_embed]
  exact congrArg embed (HuffmanCode.eval_CODES_eq_top valQTop rfl)

theorem app_normals_eq_top_of_basisNondet {x : Completion} (hx : IsBasisNondet x) :
    app (embed NORMALS) x = TOP := by
  rcases hx with ⟨i, hi⟩
  refine le_antisymm (Completion.le_embed_top _) ?_
  rw [← hi]
  exact Completion.app_mono
    ((Completion.embed_le_iff _ _).mpr
      (Hstar.Oracle.BohmSeparation.encode_le_basisJoin
        Hstar.Oracle.BohmSeparation.ikfLiteralBasis i))
    le_rfl

private theorem normals_eq_ikf :
    NORMALS = Algebra.denote .identity ⊔ Algebra.denote .k ⊔ Behavior.falseSelector := by
  change Hstar.Oracle.BohmSeparation.basisJoin Hstar.Oracle.BohmSeparation.ikfLiteralBasis = _
  rw [Hstar.Oracle.BohmSeparation.basisJoin]
  have hlist : List.ofFn Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode =
      [Algebra.denote .identity, Algebra.denote .k, Behavior.falseSelector] := by
    have h0 : Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 0 =
        Algebra.denote .identity := by
      apply Behavior.ext; intro x
      change Behavior.app (Oracle.PureNormal.denote Fin.elim0 (.lam (.head 0 .nil))) x = _
      rw [Oracle.PureNormal.denote_lam_apply, Oracle.PureNormal.denote_head, Behavior.identity_apply]
      rfl
    have h1 : Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 1 =
        Algebra.denote .k := by
      apply Behavior.ext; intro x; apply Behavior.ext; intro y
      change Behavior.app (Behavior.app
        (Oracle.PureNormal.denote Fin.elim0 (.lam (.lam (.head 1 .nil)))) x) y = _
      rw [Oracle.PureNormal.denote_lam_apply, Oracle.PureNormal.denote_lam_apply,
        Oracle.PureNormal.denote_head, Behavior.k_apply]
      rfl
    have h2 : Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 2 =
        Behavior.falseSelector := by
      apply Behavior.ext; intro x; apply Behavior.ext; intro y
      change Behavior.app (Behavior.app
        (Oracle.PureNormal.denote Fin.elim0 (.lam (.lam (.head 0 .nil)))) x) y = _
      rw [Oracle.PureNormal.denote_lam_apply, Oracle.PureNormal.denote_lam_apply,
        Oracle.PureNormal.denote_head, Behavior.falseSelector_apply]
      rfl
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue]
    exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 (congrArg₂ List.cons h2 rfl))
  rw [hlist]
  simp only [Hstar.Oracle.BohmSeparation.foldJoin, sup_bot_eq]
  rw [sup_assoc]

private theorem pureDet_ofTerm_b' : Completed.PureDet (Code.ofTerm .b) := by
  dsimp only [Term.b, Code.ofTerm]; repeat constructor

private theorem pureDet_ofTerm_c' : Completed.PureDet (Code.ofTerm .c) := by
  dsimp only [Term.c, Term.b, Code.ofTerm]; repeat constructor

private theorem pureDet_ofTerm_identity' : Completed.PureDet (Code.ofTerm .identity) := by
  dsimp only [Term.identity, Code.ofTerm]; repeat constructor

theorem not_top_le_app_normals_of_deterministic {x : Completion} (hx : Completed.Deterministic x) :
    ¬ TOP ≤ app (embed NORMALS) x := by
  rcases hx with ⟨cx, hcx, hxc⟩
  intro htop
  have hle : TOP ≤ app (embed NORMALS) (embed (Behavior.ofCode cx)) :=
    htop.trans (Completion.app_mono le_rfl hxc)
  rw [Completion.app_embed, Completion.embed_le_iff, normals_eq_ikf,
    Behavior.sup_app, Behavior.sup_app] at hle
  let cI : Code := .app (Code.ofTerm .identity) cx
  let cK : Code := .app .k cx
  let cF : Code := .app (.app .k (Code.ofTerm .identity)) cx
  have hcs : ∀ c ∈ [cI, cK, cF], Completed.PureDet c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact .app pureDet_ofTerm_identity' hcx
    · exact .app .k hcx
    · exact .app (.app .k pureDet_ofTerm_identity') hcx
  have hfold : Behavior.app (Algebra.denote .identity) (Behavior.ofCode cx) ⊔
      Behavior.app (Algebra.denote .k) (Behavior.ofCode cx) ⊔
      Behavior.app Behavior.falseSelector (Behavior.ofCode cx) ≤
      ([cI, cK, cF] : List Code).foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥ := by
    simp only [List.foldr_cons, List.foldr_nil, sup_bot_eq]
    have hI : Behavior.ofCode cI = Behavior.app (Algebra.denote .identity) (Behavior.ofCode cx) := by
      simp only [cI, ← Behavior.app_ofCode, ← Behavior.denote_eq]
    have hK : Behavior.ofCode cK = Behavior.app (Algebra.denote .k) (Behavior.ofCode cx) := rfl
    have hF : Behavior.ofCode cF = Behavior.app Behavior.falseSelector (Behavior.ofCode cx) := by
      simp only [cF, ← Behavior.app_ofCode, ← Behavior.denote_eq]; rfl
    rw [hI, hK, hF, sup_assoc]
  exact Completed.PureDet.not_top_le_list hcs (hle.trans hfold)

theorem not_top_le_tran_normals_of_deterministic {x : Completion} (hx : Completed.Deterministic x) :
    ¬ TOP ≤ app (app (embed (Algebra.denote .c)) (embed NORMALS)) x := by
  rcases hx with ⟨cx, hcx, hxc⟩
  intro htop
  have hle : TOP ≤ app (app (embed (Algebra.denote .c)) (embed NORMALS)) (embed (Behavior.ofCode cx)) :=
    htop.trans (Completion.app_mono le_rfl hxc)
  rw [Completion.app_embed, Completion.app_embed, Completion.embed_le_iff, normals_eq_ikf] at hle
  have hc_sup (f g a : Behavior) :
      Behavior.app (Behavior.app (Algebra.denote .c) (f ⊔ g)) a =
        Behavior.app (Behavior.app (Algebra.denote .c) f) a ⊔
        Behavior.app (Behavior.app (Algebra.denote .c) g) a := by
    apply Behavior.ext; intro y
    rw [Behavior.sup_app, c_app, c_app, c_app, Behavior.sup_app, Behavior.sup_app]
  rw [hc_sup, hc_sup] at hle
  let cI : Code := .app (.app (Code.ofTerm .c) (Code.ofTerm .identity)) cx
  let cK : Code := .app (.app (Code.ofTerm .c) .k) cx
  let cF : Code := .app (.app (Code.ofTerm .c) (.app .k (Code.ofTerm .identity))) cx
  have hcs : ∀ c ∈ [cI, cK, cF], Completed.PureDet c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact .app (.app pureDet_ofTerm_c' pureDet_ofTerm_identity') hcx
    · exact .app (.app pureDet_ofTerm_c' .k) hcx
    · exact .app (.app pureDet_ofTerm_c' (.app .k pureDet_ofTerm_identity')) hcx
  have hfold : Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .identity)) (Behavior.ofCode cx) ⊔
      Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .k)) (Behavior.ofCode cx) ⊔
      Behavior.app (Behavior.app (Algebra.denote .c) Behavior.falseSelector) (Behavior.ofCode cx) ≤
      ([cI, cK, cF] : List Code).foldr (fun c acc => Behavior.ofCode c ⊔ acc) ⊥ := by
    simp only [List.foldr_cons, List.foldr_nil, sup_bot_eq]
    have hI : Behavior.ofCode cI =
        Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .identity)) (Behavior.ofCode cx) := by
      simp only [cI, ← Behavior.app_ofCode, ← Behavior.denote_eq]
    have hK : Behavior.ofCode cK =
        Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .k)) (Behavior.ofCode cx) := by
      simp only [cK, ← Behavior.app_ofCode, ← Behavior.denote_eq]; rfl
    have hF : Behavior.ofCode cF =
        Behavior.app (Behavior.app (Algebra.denote .c) Behavior.falseSelector) (Behavior.ofCode cx) := by
      simp only [cF, ← Behavior.app_ofCode, ← Behavior.denote_eq]; rfl
    rw [hI, hK, hF, sup_assoc]
  exact Completed.PureDet.not_top_le_list hcs (hle.trans hfold)

theorem testcode_inr_j_top :
    app (embed TESTCODE) (app INR (embed (Algebra.denote .j))) = TOP := by
  have h1 : Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 1 =
      Algebra.denote .k := by
    apply Behavior.ext; intro x; apply Behavior.ext; intro y
    change Behavior.app (Behavior.app
      (Oracle.PureNormal.denote Fin.elim0 (.lam (.lam (.head 1 .nil)))) x) y = _
    rw [Oracle.PureNormal.denote_lam_apply, Oracle.PureNormal.denote_lam_apply,
      Oracle.PureNormal.denote_head, Behavior.k_apply]
    rfl
  have hK : Behavior.app TESTCODE (Behavior.inr (Algebra.denote .k)) = Algebra.denote .identity := by
    have h := CompletedHuffmanGame.testcode_inr_literal codeShapeL 3
      Hstar.Oracle.BohmSeparation.ikfLiteralBasis 1
    rw [h1, Completion.app_embed, Completion.app_embed] at h
    exact Completion.embedding.injective h
  have hKj : (Algebra.denote .k : Behavior) ≤ Algebra.denote .j := by
    have h := Completed.j_eq_k_sup_falseSelector
    rw [← Completion.embed_sup] at h
    rw [Completion.embedding.injective h]
    exact le_sup_left
  have hsemi : Behavior.app rawSemi (Behavior.app TESTCODE (Behavior.inr (Algebra.denote .j))) =
      Behavior.app TESTCODE (Behavior.inr (Algebra.denote .j)) := by
    have h := semi_testcode (app INR (embed (Algebra.denote .j)))
    simp only [Completion.app_embed] at h
    exact Completion.embedding.injective h
  rw [Completion.app_embed, Completion.app_embed]
  congr 1
  rcases (TestingLogic.rawSemi_fixed_iff _).mp hsemi with hbot | hid | htop
  · exfalso
    have hle : (Algebra.denote .identity : Behavior) ≤ ⊥ := by
      rw [← hK, ← hbot]
      exact Behavior.app_mono le_rfl (Behavior.app_mono le_rfl hKj)
    exact Behavior.bot_ne_top (le_antisymm bot_le (by
      have := Behavior.app_mono hle (le_refl (Top.top : Behavior))
      rwa [Behavior.identity_apply, Behavior.bot_apply] at this))
  · exfalso
    have hc : app (embed CODE) (app (embed CODE) (app INR (embed (Algebra.denote .j)))) =
        app (embed CODE) (app INR (embed (Algebra.denote .j))) := by
      approximate_completion
      exact (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
    have hv : app (embed TESTCODE) (app (embed CODE) (app INR (embed (Algebra.denote .j)))) = I := by
      rw [testcode_code, Completion.app_embed, Completion.app_embed]
      exact congrArg embed hid
    obtain ⟨t, ht⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hc hv
    have hle : Behavior.inr (Algebra.denote .j) ≤ t.code := by
      have hext : app INR (embed (Algebra.denote .j)) ≤
          app (embed CODE) (app INR (embed (Algebra.denote .j))) := by
        approximate_completion
        exact (HuffmanCode.data (root := codeShape) trivial).isClosure.extensive _
      rw [ht, Completion.app_embed, Completion.embed_le_iff] at hext
      exact hext
    cases t with
    | inl tL =>
      have hcontra := Behavior.app_mono (Behavior.app_mono hle (le_refl (⊥ : Behavior)))
        (le_refl (Behavior.app (Algebra.denote .k) Top.top))
      rw [Behavior.inr_apply, Behavior.k_apply] at hcontra
      change Top.top ≤ Behavior.app (Behavior.app (Behavior.inl tL.code) ⊥)
        (Behavior.app (Algebra.denote .k) Top.top) at hcontra
      rw [Behavior.inl_apply, Behavior.bot_apply] at hcontra
      exact Behavior.bot_ne_top (le_bot_iff.mp hcontra).symm
    | inr tR =>
      cases tR with
      | literal _ i =>
        have hle' : (Algebra.denote .j : Behavior) ≤
            Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i := by
          have h1' := Behavior.app_mono (Behavior.app_mono hle (le_refl (⊥ : Behavior)))
            (le_refl (Algebra.denote .identity))
          change Behavior.app (Behavior.app (Behavior.inr (Algebra.denote .j)) ⊥)
              (Algebra.denote .identity) ≤
            Behavior.app (Behavior.app (Behavior.inr
              (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i)) ⊥)
              (Algebra.denote .identity) at h1'
          simpa only [Behavior.inr_apply, Behavior.identity_apply] using h1'
        have hdet : Completed.Deterministic
            (embed (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i)) := by
          have hnorm : Completed.isNormal
              (embed (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode i)) :=
            match i with
            | ⟨0, _⟩ => ⟨_, ⟨.lam (.head 0 .nil), rfl⟩, rfl⟩
            | ⟨1, _⟩ => ⟨_, ⟨.lam (.lam (.head 1 .nil)), rfl⟩, rfl⟩
            | ⟨2, _⟩ => ⟨_, ⟨.lam (.lam (.head 0 .nil)), rfl⟩, rfl⟩
          exact Completed.deterministic_of_isNormal hnorm
        exact Completed.not_deterministic_j
          (Completed.deterministic_mono hdet ((Completion.embed_le_iff _ _).mpr hle'))
  · exact htop

private theorem b_app (f g x : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (Algebra.denote .b) f) g) x =
      Behavior.app f (Behavior.app g x) :=
  Algebra.b_apply (D := Behavior) f g x

theorem comp_code_b_eq_div :
    comp (embed CODE) (embed (Algebra.denote .b)) = embed Behavior.div := by
  rw [Completed.comp_embed]
  congr 1
  apply Behavior.ext; intro x
  rw [Behavior.comp_apply]
  rcases Behavior.div_range x with hbot | htop
  · have hx : x = ⊥ := by
      have := Behavior.le_div x
      rw [hbot] at this
      exact le_bot_iff.mp this
    rw [hbot, hx]
    have hb : Behavior.app (Algebra.denote .b) (⊥ : Behavior) = ⊥ := by
      apply Behavior.ext; intro g; apply Behavior.ext; intro y
      rw [b_app, Behavior.bot_apply, Behavior.bot_apply, Behavior.bot_apply]
    rw [hb]
    have hcb := code_bot
    rw [Completion.app_embed] at hcb
    exact Completion.embedding.injective hcb
  · rw [htop]
    have hxne : Behavior.app x Top.top ≠ ⊥ := by
      intro hxt
      have hx : x = ⊥ := by
        apply Behavior.ext; intro y
        rw [Behavior.bot_apply]
        exact le_bot_iff.mp ((Behavior.app_mono le_rfl le_top).trans hxt.le)
      rw [hx, Behavior.div_bot] at htop
      exact Behavior.bot_ne_top htop
    have hsum_le : sumCast ≤ CODE :=
      (sumCast_le_shape_sum codeShapeL codeShapeR _).trans
        ((HuffmanCode.shape_unfold codeShape).symm.le.trans (shape_le_code codeShape))
    have hcode_idem : Behavior.app CODE (Behavior.app sumCast (Behavior.app (Algebra.denote .b) x)) =
        Behavior.app CODE (Behavior.app (Algebra.denote .b) x) := by
      apply le_antisymm
      · exact (Behavior.app_mono le_rfl (Behavior.app_mono hsum_le le_rfl)).trans
          ((HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _).le
      · exact Behavior.app_mono le_rfl (sumCast_extensive _)
    rw [← hcode_idem]
    rcases (sumCast_fixed_iff _).mp (sumCast_idempotent (Behavior.app (Algebra.denote .b) x)) with
      h | ⟨a, h⟩ | ⟨a, h⟩ | h
    · rw [h]
      exact le_antisymm le_top ((HuffmanCode.data (root := codeShape) trivial).isClosure.extensive _)
    · rw [h]
      have hbx : Behavior.app (Algebra.denote .b) x ≤ Behavior.inl a :=
        (sumCast_extensive _).trans h.le
      let g : Behavior := Behavior.app (Behavior.app (Algebra.denote .c)
        (Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .identity)) ⊥)) ⊥
      let y : Behavior := Behavior.app (Algebra.denote .k) (Behavior.app (Algebra.denote .k) Top.top)
      have hg : ∀ u : Behavior, Behavior.app g u = Behavior.app (Behavior.app u ⊥) ⊥ := fun u => by
        dsimp only [g]; rw [c_app, c_app, Behavior.identity_apply]
      have hgy : Behavior.app g y = Top.top := by
        rw [hg, Behavior.k_apply, Behavior.k_apply]
      have hle_a : Behavior.app x Top.top ≤ Behavior.app (Behavior.app a ⊥) ⊥ := by
        have h1 := Behavior.app_mono (Behavior.app_mono hbx (le_refl g)) (le_refl y)
        rw [b_app, hgy, Behavior.inl_apply, hg] at h1
        exact h1
      have hsum_a : Behavior.app sumCast a = Top.top := by
        rcases (sumCast_fixed_iff _).mp (sumCast_idempotent a) with h' | ⟨b, h'⟩ | ⟨b, h'⟩ | h'
        · exact h'
        · exfalso
          have ha : a ≤ Behavior.inl b := (sumCast_extensive a).trans h'.le
          have hbot : Behavior.app (Behavior.app a ⊥) ⊥ = ⊥ := by
            refine le_bot_iff.mp ((Behavior.app_mono (Behavior.app_mono ha le_rfl) le_rfl).trans ?_)
            rw [Behavior.inl_apply, Behavior.bot_apply]
          exact hxne (le_bot_iff.mp (hle_a.trans hbot.le))
        · exfalso
          have ha : a ≤ Behavior.inr b := (sumCast_extensive a).trans h'.le
          have hbot : Behavior.app (Behavior.app a ⊥) ⊥ = ⊥ := by
            refine le_bot_iff.mp ((Behavior.app_mono (Behavior.app_mono ha le_rfl) le_rfl).trans ?_)
            rw [Behavior.inr_apply, Behavior.bot_apply]
          exact hxne (le_bot_iff.mp (hle_a.trans hbot.le))
        · exfalso
          have ha : a ≤ ⊥ := (sumCast_extensive a).trans h'.le
          have hbot : Behavior.app (Behavior.app a ⊥) ⊥ = ⊥ := by
            refine le_bot_iff.mp ((Behavior.app_mono (Behavior.app_mono ha le_rfl) le_rfl).trans ?_)
            rw [Behavior.bot_apply, Behavior.bot_apply]
          exact hxne (le_bot_iff.mp (hle_a.trans hbot.le))
      have hinl_sum : Behavior.inl (Behavior.app sumCast a) ≤ Behavior.app CODE (Behavior.inl a) := by
        have h1 : Behavior.inl (Behavior.app sumCast a) ≤
            Behavior.inl (Behavior.app (Behavior.app (HuffmanCode.layerOf codeShapeL)
              (HuffmanCode.shape codeShape)) a) :=
          Behavior.app_mono le_rfl (Behavior.app_mono (sumCast_le_shape_sum _ _ _) le_rfl)
        have h2 : Behavior.inl (Behavior.app (Behavior.app (HuffmanCode.layerOf codeShapeL)
              (HuffmanCode.shape codeShape)) a) =
            Behavior.app (TestingLogic.Testable.sumMap
              (Behavior.app (HuffmanCode.layerOf codeShapeL) (HuffmanCode.shape codeShape))
              (Behavior.app (HuffmanCode.layerOf codeShapeR) (HuffmanCode.shape codeShape)))
              (Behavior.inl a) := by
          rw [TestingLogic.Testable.sumMap_apply, Behavior.inl_apply]
          exact (Algebra.b_apply (D := Behavior) _ _ _).symm
        have h3 : Behavior.app (TestingLogic.Testable.sumMap
              (Behavior.app (HuffmanCode.layerOf codeShapeL) (HuffmanCode.shape codeShape))
              (Behavior.app (HuffmanCode.layerOf codeShapeR) (HuffmanCode.shape codeShape)))
              (Behavior.inl a) ≤
            Behavior.app (HuffmanCode.shape codeShape) (Behavior.inl a) := by
          conv_rhs => rw [HuffmanCode.shape_unfold, codeShape, HuffmanCode.layerOf_sum,
            TestingLogic.Testable.sumType]
          exact (Behavior.app_mono le_rfl (intersection_extensive _ _ (Behavior.inl a))).trans
            (intersection_right _ _ (Behavior.inl a))
        exact h1.trans ((h2 ▸ h3).trans (Behavior.app_mono (shape_le_code codeShape) le_rfl))
      rw [hsum_a] at hinl_sum
      have htest_top : Behavior.app (HuffmanCode.test codeShape) (Behavior.inl Top.top) = Top.top := by
        rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
          TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
          codeShapeL, HuffmanCode.visitOf_sum,
          TestingLogic.Testable.branchTest_top]
      have hidem : Behavior.app CODE (Behavior.app CODE (Behavior.inl a)) =
          Behavior.app CODE (Behavior.inl a) :=
        (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
      have hcast := ((HuffmanCode.cast_iff codeShape (Behavior.app CODE (Behavior.inl a))).mp hidem).2
      have htop_le : Top.top ≤ Behavior.app CODE (Behavior.inl a) := by
        calc Top.top = Behavior.app Top.top (⊥ : Behavior) :=
              (Behavior.top_apply _).symm
          _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.inl Top.top)) ⊥ := by
              rw [htest_top]
          _ ≤ Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.app CODE (Behavior.inl a))) ⊥ :=
              Behavior.app_mono (Behavior.app_mono le_rfl hinl_sum) le_rfl
          _ ≤ Behavior.app CODE (Behavior.inl a) := hcast
      exact le_antisymm le_top htop_le
    · exfalso
      have hbx : Behavior.app (Algebra.denote .b) x ≤ Behavior.inr a :=
        (sumCast_extensive _).trans h.le
      have h1 := Behavior.app_mono
        (Behavior.app_mono hbx (le_refl (Behavior.app (Algebra.denote .k) Top.top))) (le_refl ⊥)
      rw [b_app, Behavior.k_apply, Behavior.inr_apply, Behavior.bot_apply] at h1
      exact hxne (le_bot_iff.mp h1)
    · exfalso
      have hbx : Behavior.app (Algebra.denote .b) x ≤ ⊥ := (sumCast_extensive _).trans h.le
      have h1 := Behavior.app_mono (Behavior.app_mono hbx (le_refl (Algebra.denote .identity)))
        (le_refl Top.top)
      rw [b_app, Behavior.identity_apply, Behavior.bot_apply, Behavior.bot_apply] at h1
      exact hxne (le_bot_iff.mp h1)

theorem codes_unfold_eq :
    embed CODES =
      embed QBOT ⊔ embed QTOP ⊔
      app (app (embed QJOIN) (embed CODES)) (embed CODES) ⊔
      app (app (embed QAPP) (embed CODES)) (embed CODES) ⊔
      app INR (embed NORMALS) := by
  simp only [Completion.app_embed, ← Completion.embed_sup, qjoin_pure, qapp_pure]
  congr 1
  conv_lhs => rw [CODES, HuffmanCode.CODES_unfold]
  simp only [codeShape, codeShapeL, codeShapeR,
    HuffmanCode.codesWrap_sum, HuffmanCode.codesWrap_bool, HuffmanCode.codesWrap_bin,
    HuffmanCode.codesWrap_literal, Behavior.comp_apply, Behavior.identity_apply]
  rfl

theorem codes_le_split :
    embed CODES ≤ app INL (app (app (embed CODES) I) BOT) ⊔ app INR (embed NORMALS) := by
  have hcodes : CODES = QBOT ⊔ QTOP ⊔
      Behavior.app (Behavior.app QJOIN CODES) CODES ⊔
      Behavior.app (Behavior.app QAPP CODES) CODES ⊔
      Behavior.inr NORMALS := by
    have h := codes_unfold_eq
    simp only [Completion.app_embed, ← Completion.embed_sup] at h
    exact Completion.embedding.injective h
  simp only [Completion.app_embed, ← Completion.embed_sup, Completion.embed_le_iff]
  have hL : Behavior.app (Behavior.app CODES (Algebra.denote .identity)) ⊥ =
      Behavior.inl (Behavior.inl (Algebra.denote .k)) ⊔
      Behavior.inl (Behavior.inl Behavior.falseSelector) ⊔
      Behavior.inl (Behavior.inr (Algebra.pair CODES CODES)) ⊔
      Behavior.inr (Algebra.pair CODES CODES) := by
    conv_lhs => rw [hcodes, qjoin_pure, qapp_pure]
    simp only [QBOT, QTOP, Behavior.sup_app, Behavior.inl_apply, Behavior.inr_apply,
      Behavior.identity_apply, Behavior.bot_apply, sup_bot_eq]
  rw [hL]
  conv_lhs => rw [hcodes, qjoin_pure, qapp_pure]
  simp only [QBOT, QTOP, sup_le_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, le_sup_right⟩
  · exact (Behavior.app_mono le_rfl (le_sup_of_le_left (le_sup_of_le_left le_sup_left))).trans le_sup_left
  · exact (Behavior.app_mono le_rfl (le_sup_of_le_left (le_sup_of_le_left le_sup_right))).trans le_sup_left
  · exact (Behavior.app_mono le_rfl (le_sup_of_le_left le_sup_right)).trans le_sup_left
  · exact (Behavior.app_mono le_rfl le_sup_right).trans le_sup_left

theorem not_top_le_codes_i_bot : ¬ TOP ≤ app (app (embed CODES) I) BOT := by
  intro hle
  simp only [Completion.app_embed, Completion.embed_le_iff] at hle
  have hcodes : CODES = QBOT ⊔ QTOP ⊔
      Behavior.app (Behavior.app QJOIN CODES) CODES ⊔
      Behavior.app (Behavior.app QAPP CODES) CODES ⊔
      Behavior.inr NORMALS := by
    have h := codes_unfold_eq
    simp only [Completion.app_embed, ← Completion.embed_sup] at h
    exact Completion.embedding.injective h
  have hbot : Behavior.app (Behavior.app (Behavior.app (Behavior.app CODES (Algebra.denote .identity)) ⊥) ⊥) ⊥ = ⊥ := by
    rw [hcodes, qjoin_pure, qapp_pure]
    simp only [QBOT, QTOP, Behavior.sup_app, Behavior.inl_apply, Behavior.inr_apply,
      Behavior.identity_apply, Behavior.bot_apply, sup_idem]
  have htop := Behavior.app_mono (Behavior.app_mono hle (le_refl (⊥ : Behavior))) (le_refl (⊥ : Behavior))
  rw [Behavior.top_apply, Behavior.top_apply, hbot] at htop
  exact Behavior.bot_ne_top (le_bot_iff.mp htop).symm

theorem codes_i_bot_bot_bot :
    app (app (app (app (embed CODES) I) BOT) BOT) BOT = BOT := by
  have hcodes : CODES = QBOT ⊔ QTOP ⊔
      Behavior.app (Behavior.app QJOIN CODES) CODES ⊔
      Behavior.app (Behavior.app QAPP CODES) CODES ⊔
      Behavior.inr NORMALS := by
    have h := codes_unfold_eq
    simp only [Completion.app_embed, ← Completion.embed_sup] at h
    exact Completion.embedding.injective h
  simp only [Completion.app_embed]
  congr 1
  rw [hcodes, qjoin_pure, qapp_pure]
  simp only [QBOT, QTOP, Behavior.sup_app, Behavior.inl_apply, Behavior.inr_apply,
    Behavior.identity_apply, Behavior.bot_apply, sup_idem]

theorem finiteDet_normals : Completed.FiniteDet (embed NORMALS) := by
  let cI : Code := Code.ofTerm .identity
  let cK : Code := .k
  let cF : Code := .app .k (Code.ofTerm .identity)
  refine ⟨[cI, cK, cF], fun c hc => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact pureDet_ofTerm_identity'
    · exact .k
    · exact .app .k pureDet_ofTerm_identity'
  · rw [Completion.embed_le_iff, normals_eq_ikf]
    simp only [List.foldr_cons, List.foldr_nil, sup_bot_eq]
    have hI : Behavior.ofCode cI = Algebra.denote .identity := (Behavior.denote_eq .identity).symm
    have hK : Behavior.ofCode cK = Algebra.denote .k := rfl
    have hF : Behavior.ofCode cF = Behavior.falseSelector := by
      simp only [cF, ← Behavior.app_ofCode, ← Behavior.denote_eq]; rfl
    rw [hI, hK, hF, sup_assoc]

theorem le_app_normals_bot_of_subLiteral {x : Completion} (hx : IsSubLiteral x) :
    x ≤ app (embed NORMALS) BOT := by
  rw [hx, Completion.app_embed, Completion.embed_le_iff, normals_eq_ikf,
    Behavior.sup_app, Behavior.sup_app]
  have hF : Behavior.app Behavior.falseSelector (⊥ : Behavior) = Algebra.denote .identity := by
    change Behavior.app (Behavior.app (Algebra.denote .k) (Algebra.denote .identity)) ⊥ = _
    exact Behavior.k_apply _ _
  rw [hF]
  exact le_sup_right

private theorem eq_top_of_basisNondet {x : Completion} (hx : IsBasisNondet x) : x = TOP := by
  rcases hx with ⟨i, hi⟩
  match i with
  | ⟨0, _⟩ =>
    have h0 : Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 0 =
        Algebra.denote .identity := ikf_encode_zero
    change app (embed (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 0)) x = TOP at hi
    rw [h0] at hi
    have hId : app I x = x := by
      approximate_completion
      exact Behavior.identity_apply _
    exact hId.symm.trans hi
  | ⟨1, _⟩ =>
    have h1 : Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 1 =
        Algebra.denote .k := by
      apply Behavior.ext; intro a; apply Behavior.ext; intro b
      change Behavior.app (Behavior.app
        (Oracle.PureNormal.denote Fin.elim0 (.lam (.lam (.head 1 .nil)))) a) b = _
      rw [Oracle.PureNormal.denote_lam_apply, Oracle.PureNormal.denote_lam_apply,
        Oracle.PureNormal.denote_head, Behavior.k_apply]
      rfl
    change app (embed (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 1)) x = TOP at hi
    rw [h1] at hi
    have hK : app (app K x) BOT = x := by
      approximate_completion
      exact Behavior.k_apply _ _
    have htop := congrArg (fun f => app f BOT) hi
    rw [hK, Completion.app_embed, Behavior.top_apply] at htop
    exact htop
  | ⟨2, _⟩ =>
    have h2 : Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 2 =
        Behavior.falseSelector := by
      apply Behavior.ext; intro a; apply Behavior.ext; intro b
      change Behavior.app (Behavior.app
        (Oracle.PureNormal.denote Fin.elim0 (.lam (.lam (.head 0 .nil)))) a) b = _
      rw [Oracle.PureNormal.denote_lam_apply, Oracle.PureNormal.denote_lam_apply,
        Oracle.PureNormal.denote_head, Behavior.falseSelector_apply]
      rfl
    change app (embed (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 2)) x = TOP at hi
    rw [h2] at hi
    have hF : app F x = I := by
      approximate_completion
      change Behavior.app (Behavior.app (Algebra.denote .k) (Algebra.denote .identity)) _ = _
      exact Behavior.k_apply _ _
    rw [hF] at hi
    exact False.elim (Completed.deterministic_not_top_le
      (Completed.deterministic_of_isNormal (Completed.isNormal_of_isNormalOp Completed.isNormalOp_identity))
      hi.ge)

theorem tran_normals_eq_top_of_basisNondet {x : Completion} (hx : IsBasisNondet x) :
    app (app (embed (Algebra.denote .c)) (embed NORMALS)) x = TOP := by
  rw [eq_top_of_basisNondet hx, Completion.app_embed, Completion.app_embed]
  congr 1
  apply Behavior.ext; intro y
  rw [c_app, Behavior.top_apply, normals_eq_ikf, Behavior.sup_app, Behavior.sup_app,
    Behavior.sup_app, Behavior.sup_app, Behavior.falseSelector_apply]
  exact le_antisymm le_top le_sup_right

theorem comp_eval_inl_apply (x : Completion) :
    app (comp (embed EVAL) INL) x =
      app (app x (comp (embed EVAL) (comp INL INL)))
        (comp (embed EVAL) (comp INL INR)) := by
  rw [Completion.comp_apply]
  exact eval_inl_apply x

private theorem code_pair_top_left (x : Behavior) :
    Behavior.app CODE (Behavior.inl (Behavior.inr (Algebra.pair Top.top x))) = Top.top := by
  apply le_antisymm le_top
  have htest : Behavior.app (HuffmanCode.test codeShape)
      (Behavior.inl (Behavior.inr (Algebra.pair Top.top x))) = Top.top := by
    have htt : Behavior.app (HuffmanCode.test codeShape) Top.top = Top.top :=
      HuffmanCode.test_top (root := codeShape) trivial
    rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
      TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
      codeShapeL, HuffmanCode.visitOf_sum,
      TestingLogic.Testable.branchTest_inr (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
      HuffmanCode.visitOf_bin,
      TestingLogic.Testable.prodTest, TestingLogic.testAnd_apply,
      TestingLogic.Testable.fieldTest_apply, Behavior.pair_k_apply,
      ← codeShapeL, ← codeShape, htt, Behavior.top_apply, top_sup_eq]
  have hext : Behavior.inl (Behavior.inr (Algebra.pair Top.top x)) ≤
      Behavior.app CODE (Behavior.inl (Behavior.inr (Algebra.pair Top.top x))) :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.extensive _
  have hidem : Behavior.app CODE (Behavior.app CODE (Behavior.inl (Behavior.inr (Algebra.pair Top.top x)))) =
      Behavior.app CODE (Behavior.inl (Behavior.inr (Algebra.pair Top.top x))) :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
  have hcast := ((HuffmanCode.cast_iff codeShape _).mp hidem).2
  calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
    _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape)
          (Behavior.inl (Behavior.inr (Algebra.pair Top.top x)))) ⊥ := by rw [htest]
    _ ≤ Behavior.app (Behavior.app (HuffmanCode.test codeShape)
          (Behavior.app CODE (Behavior.inl (Behavior.inr (Algebra.pair Top.top x))))) ⊥ :=
        Behavior.app_mono (Behavior.app_mono le_rfl hext) le_rfl
    _ ≤ _ := hcast

private theorem code_qjoin_top_left (x : Behavior) :
    Behavior.app CODE (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair Top.top x)))) = Top.top := by
  apply le_antisymm le_top
  have htest : Behavior.app (HuffmanCode.test codeShape)
      (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair Top.top x)))) = Top.top := by
    have htt : Behavior.app (HuffmanCode.test codeShape) Top.top = Top.top :=
      HuffmanCode.test_top (root := codeShape) trivial
    rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
      TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
      codeShapeL, HuffmanCode.visitOf_sum,
      TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
      HuffmanCode.visitOf_sum,
      TestingLogic.Testable.branchTest_inr (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
      HuffmanCode.visitOf_bin,
      TestingLogic.Testable.prodTest, TestingLogic.testAnd_apply,
      TestingLogic.Testable.fieldTest_apply, Behavior.pair_k_apply,
      ← codeShapeL, ← codeShape, htt, Behavior.top_apply, top_sup_eq]
  have hext : Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair Top.top x))) ≤
      Behavior.app CODE (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair Top.top x)))) :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.extensive _
  have hidem : Behavior.app CODE (Behavior.app CODE (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair Top.top x))))) =
      Behavior.app CODE (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair Top.top x)))) :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
  have hcast := ((HuffmanCode.cast_iff codeShape _).mp hidem).2
  calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
    _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape)
          (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair Top.top x))))) ⊥ := by rw [htest]
    _ ≤ Behavior.app (Behavior.app (HuffmanCode.test codeShape)
          (Behavior.app CODE (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair Top.top x)))))) ⊥ :=
        Behavior.app_mono (Behavior.app_mono le_rfl hext) le_rfl
    _ ≤ _ := hcast

theorem comp_code_qapp_top : comp (embed CODE) (app (embed QAPP) TOP) = TOP := by
  rw [Completion.app_embed, Completed.comp_embed]
  congr 1
  apply Behavior.ext; intro x
  rw [Behavior.comp_apply, Behavior.top_apply, qapp_pure]
  exact code_pair_top_left x

theorem comp_code_qjoin_top : comp (embed CODE) (app (embed QJOIN) TOP) = TOP := by
  rw [Completion.app_embed, Completed.comp_embed]
  congr 1
  apply Behavior.ext; intro x
  rw [Behavior.comp_apply, Behavior.top_apply, qjoin_pure]
  exact code_qjoin_top_left x

theorem code_inl_inl_top : app (embed CODE) (app INL (app INL TOP)) = TOP := by
  simp only [Completion.app_embed]
  congr 1
  apply le_antisymm le_top
  have htest : Behavior.app (HuffmanCode.test codeShape) (Behavior.inl (Behavior.inl Top.top)) = Top.top := by
    rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
      TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
      codeShapeL, HuffmanCode.visitOf_sum,
      TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
      HuffmanCode.visitOf_sum, TestingLogic.Testable.branchTest_top]
  have hext : Behavior.inl (Behavior.inl Top.top) ≤ Behavior.app CODE (Behavior.inl (Behavior.inl Top.top)) :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.extensive _
  have hidem : Behavior.app CODE (Behavior.app CODE (Behavior.inl (Behavior.inl Top.top))) =
      Behavior.app CODE (Behavior.inl (Behavior.inl Top.top)) :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
  have hcast := ((HuffmanCode.cast_iff codeShape _).mp hidem).2
  calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
    _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.inl (Behavior.inl Top.top))) ⊥ := by
        rw [htest]
    _ ≤ Behavior.app (Behavior.app (HuffmanCode.test codeShape)
          (Behavior.app CODE (Behavior.inl (Behavior.inl Top.top)))) ⊥ :=
        Behavior.app_mono (Behavior.app_mono le_rfl hext) le_rfl
    _ ≤ _ := hcast

theorem code_inr_j_top : app (embed CODE) (app INR (embed (Algebra.denote .j))) = TOP := by
  have htc : Behavior.app TESTCODE (Behavior.inr (Algebra.denote .j)) = Top.top := by
    have h := testcode_inr_j_top
    simp only [Completion.app_embed] at h
    exact Completion.embedding.injective h
  simp only [Completion.app_embed]
  congr 1
  apply le_antisymm le_top
  have hidem : Behavior.app CODE (Behavior.app CODE (Behavior.inr (Algebra.denote .j))) =
      Behavior.app CODE (Behavior.inr (Algebra.denote .j)) :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
  have hcast := ((HuffmanCode.cast_iff codeShape _).mp hidem).2
  rw [TESTCODE, HuffmanCode.TESTCODE, Behavior.comp_apply] at htc
  calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
    _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape)
          (Behavior.app CODE (Behavior.inr (Algebra.denote .j)))) ⊥ := by rw [htc]
    _ ≤ _ := hcast

private theorem code_qapp_top_of_code_top_left {a b : Behavior}
    (ha : Behavior.app CODE a = Top.top) :
    Behavior.app CODE (Behavior.app (Behavior.app QAPP a) b) = Top.top := by
  rw [qapp_pure]
  let z : Behavior := Behavior.app CODE (Behavior.inl (Behavior.inr (Algebra.pair a b)))
  have hidem : Behavior.app CODE z = z :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
  have hcast := (HuffmanCode.cast_iff codeShape z).mp hidem
  have hext : Behavior.inl (Behavior.inr (Algebra.pair a b)) ≤ z :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.extensive _
  have hsh : Behavior.app (Behavior.app (HuffmanCode.layerOf codeShape) (HuffmanCode.shape codeShape)) z = z := by
    rw [← HuffmanCode.shape_unfold]; exact hcast.1
  rw [codeShape, HuffmanCode.layerOf_sum] at hsh
  rcases (TestingLogic.Testable.sumType_fixed_iff
      (HuffmanCode.layerOf_isClosure _ _) (HuffmanCode.layerOf_isClosure _ _)).mp hsh with
    htop | hbot | ⟨zL, hz, hzL⟩ | ⟨zR, hz, _⟩
  · exact htop
  · exfalso
    rw [hbot] at hext
    have h1 := Behavior.app_mono (Behavior.app_mono hext (le_refl (Behavior.app (Algebra.denote .k) Top.top)))
      (le_refl (⊥ : Behavior))
    rw [Behavior.inl_apply, Behavior.k_apply, Behavior.bot_apply, Behavior.bot_apply] at h1
    exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
  · change z = Top.top
    rw [hz] at hext hcast ⊢
    have hleL : Behavior.inr (Algebra.pair a b) ≤ zL := by
      have h1 := Behavior.app_mono (Behavior.app_mono hext (le_refl (Algebra.denote .identity))) (le_refl (⊥ : Behavior))
      simpa only [Behavior.inl_apply, Behavior.identity_apply] using h1
    rw [codeShapeL, HuffmanCode.layerOf_sum] at hzL
    rcases (TestingLogic.Testable.sumType_fixed_iff
        (HuffmanCode.layerOf_isClosure _ _) (HuffmanCode.layerOf_isClosure _ _)).mp hzL with
      rfl | rfl | ⟨_, rfl, _⟩ | ⟨zP, rfl, hzP⟩
    · apply le_antisymm le_top
      have htest : Behavior.app (HuffmanCode.test codeShape) (Behavior.inl Top.top) = Top.top := by
        rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
          TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
          codeShapeL, HuffmanCode.visitOf_sum, TestingLogic.Testable.branchTest_top]
      calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
        _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.inl Top.top)) ⊥ := by rw [htest]
        _ ≤ _ := hcast.2
    · exfalso
      have h1 := Behavior.app_mono (Behavior.app_mono hleL (le_refl (⊥ : Behavior)))
        (le_refl (Behavior.app (Algebra.denote .k) Top.top))
      rw [Behavior.inr_apply, Behavior.k_apply, Behavior.bot_apply, Behavior.bot_apply] at h1
      exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
    · exfalso
      have h1 := Behavior.app_mono (Behavior.app_mono hleL (le_refl (⊥ : Behavior)))
        (le_refl (Behavior.app (Algebra.denote .k) Top.top))
      rw [Behavior.inr_apply, Behavior.k_apply, Behavior.inl_apply, Behavior.bot_apply] at h1
      exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
    · have hleP : Algebra.pair a b ≤ zP := by
        have h1 := Behavior.app_mono (Behavior.app_mono hleL (le_refl (⊥ : Behavior)))
          (le_refl (Algebra.denote .identity))
        simpa only [Behavior.inr_apply, Behavior.identity_apply] using h1
      rw [HuffmanCode.layerOf_bin] at hzP
      rcases (TestingLogic.Testable.prodType_fixed_iff
          (HuffmanCode.shape_closure _) (HuffmanCode.shape_closure _)).mp hzP with
        rfl | ⟨u, v, rfl, hu, hv⟩
      · apply le_antisymm le_top
        have htest : Behavior.app (HuffmanCode.test codeShape) (Behavior.inl (Behavior.inr Top.top)) = Top.top := by
          have htt : Behavior.app (HuffmanCode.test codeShape) Top.top = Top.top :=
            HuffmanCode.test_top (root := codeShape) trivial
          rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
            TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
            codeShapeL, HuffmanCode.visitOf_sum,
            TestingLogic.Testable.branchTest_inr (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
            HuffmanCode.visitOf_bin,
            ← codeShapeL, ← codeShape,
            TestingLogic.Testable.prodTest_top_of htt htt]
        calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
          _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.inl (Behavior.inr Top.top))) ⊥ := by
              rw [htest]
          _ ≤ _ := hcast.2
      · have hau : a ≤ u := by
          have h1 := Behavior.app_mono hleP (le_refl (Algebra.denote .k))
          simpa only [Behavior.pair_k_apply] using h1
        have htu_semi := (HuffmanCode.isTest codeShape).isSemi u
        have htu : Behavior.app (HuffmanCode.test codeShape) u = Top.top := by
          rcases htu_semi with hbot | hid | htop
          · exfalso
            have hcu : Behavior.app CODE u = u :=
              (HuffmanCode.cast_iff codeShape u).mpr ⟨hu, by rw [hbot, Behavior.bot_apply]; exact _root_.bot_le⟩
            have htop_u : Top.top ≤ u := by rw [← ha, ← hcu]; exact Behavior.app_mono le_rfl hau
            have htop_t := Behavior.app_mono (le_refl (HuffmanCode.test codeShape)) htop_u
            rw [HuffmanCode.test_top (root := codeShape) trivial, hbot] at htop_t
            exact Behavior.bot_ne_top (le_bot_iff.mp htop_t).symm
          · exfalso
            have hcu : Behavior.app CODE u = u :=
              (HuffmanCode.cast_iff codeShape u).mpr ⟨hu, by rw [hid, Behavior.identity_apply]; exact _root_.bot_le⟩
            have htop_u : Top.top ≤ u := by rw [← ha, ← hcu]; exact Behavior.app_mono le_rfl hau
            have htop_t := Behavior.app_mono (le_refl (HuffmanCode.test codeShape)) htop_u
            rw [HuffmanCode.test_top (root := codeShape) trivial, hid] at htop_t
            exact Completed.deterministic_not_top_le
              (Completed.deterministic_of_isNormal (Completed.isNormal_of_isNormalOp Completed.isNormalOp_identity))
              ((Completion.embed_le_iff _ _).mpr htop_t)
          · exact htop
        apply le_antisymm le_top
        have htest : Behavior.app (HuffmanCode.test codeShape) (Behavior.inl (Behavior.inr (Algebra.pair u v))) = Top.top := by
          rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
            TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
            codeShapeL, HuffmanCode.visitOf_sum,
            TestingLogic.Testable.branchTest_inr (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
            HuffmanCode.visitOf_bin,
            TestingLogic.Testable.prodTest, TestingLogic.testAnd_apply,
            TestingLogic.Testable.fieldTest_apply, Behavior.pair_k_apply,
            ← codeShapeL, ← codeShape, htu, Behavior.top_apply, top_sup_eq]
        calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
          _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape)
                (Behavior.inl (Behavior.inr (Algebra.pair u v)))) ⊥ := by rw [htest]
          _ ≤ _ := hcast.2
  · exfalso
    rw [hz] at hext
    have h1 := Behavior.app_mono (Behavior.app_mono hext (le_refl (Behavior.app (Algebra.denote .k) Top.top)))
      (le_refl (⊥ : Behavior))
    rw [Behavior.inl_apply, Behavior.k_apply, Behavior.inr_apply, Behavior.bot_apply] at h1
    exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm

private theorem code_qapp_top_of_code_top_right {a b : Behavior}
    (hb : Behavior.app CODE b = Top.top) :
    Behavior.app CODE (Behavior.app (Behavior.app QAPP a) b) = Top.top := by
  rw [qapp_pure]
  let z : Behavior := Behavior.app CODE (Behavior.inl (Behavior.inr (Algebra.pair a b)))
  have hidem : Behavior.app CODE z = z :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
  have hcast := (HuffmanCode.cast_iff codeShape z).mp hidem
  have hext : Behavior.inl (Behavior.inr (Algebra.pair a b)) ≤ z :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.extensive _
  have hsh : Behavior.app (Behavior.app (HuffmanCode.layerOf codeShape) (HuffmanCode.shape codeShape)) z = z := by
    rw [← HuffmanCode.shape_unfold]; exact hcast.1
  rw [codeShape, HuffmanCode.layerOf_sum] at hsh
  rcases (TestingLogic.Testable.sumType_fixed_iff
      (HuffmanCode.layerOf_isClosure _ _) (HuffmanCode.layerOf_isClosure _ _)).mp hsh with
    htop | hbot | ⟨zL, hz, hzL⟩ | ⟨zR, hz, _⟩
  · exact htop
  · exfalso
    rw [hbot] at hext
    have h1 := Behavior.app_mono (Behavior.app_mono hext (le_refl (Behavior.app (Algebra.denote .k) Top.top)))
      (le_refl (⊥ : Behavior))
    rw [Behavior.inl_apply, Behavior.k_apply, Behavior.bot_apply, Behavior.bot_apply] at h1
    exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
  · change z = Top.top
    rw [hz] at hext hcast ⊢
    have hleL : Behavior.inr (Algebra.pair a b) ≤ zL := by
      have h1 := Behavior.app_mono (Behavior.app_mono hext (le_refl (Algebra.denote .identity))) (le_refl (⊥ : Behavior))
      simpa only [Behavior.inl_apply, Behavior.identity_apply] using h1
    rw [codeShapeL, HuffmanCode.layerOf_sum] at hzL
    rcases (TestingLogic.Testable.sumType_fixed_iff
        (HuffmanCode.layerOf_isClosure _ _) (HuffmanCode.layerOf_isClosure _ _)).mp hzL with
      rfl | rfl | ⟨_, rfl, _⟩ | ⟨zP, rfl, hzP⟩
    · apply le_antisymm le_top
      have htest : Behavior.app (HuffmanCode.test codeShape) (Behavior.inl Top.top) = Top.top := by
        rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
          TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
          codeShapeL, HuffmanCode.visitOf_sum, TestingLogic.Testable.branchTest_top]
      calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
        _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.inl Top.top)) ⊥ := by rw [htest]
        _ ≤ _ := hcast.2
    · exfalso
      have h1 := Behavior.app_mono (Behavior.app_mono hleL (le_refl (⊥ : Behavior)))
        (le_refl (Behavior.app (Algebra.denote .k) Top.top))
      rw [Behavior.inr_apply, Behavior.k_apply, Behavior.bot_apply, Behavior.bot_apply] at h1
      exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
    · exfalso
      have h1 := Behavior.app_mono (Behavior.app_mono hleL (le_refl (⊥ : Behavior)))
        (le_refl (Behavior.app (Algebra.denote .k) Top.top))
      rw [Behavior.inr_apply, Behavior.k_apply, Behavior.inl_apply, Behavior.bot_apply] at h1
      exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
    · have hleP : Algebra.pair a b ≤ zP := by
        have h1 := Behavior.app_mono (Behavior.app_mono hleL (le_refl (⊥ : Behavior)))
          (le_refl (Algebra.denote .identity))
        simpa only [Behavior.inr_apply, Behavior.identity_apply] using h1
      rw [HuffmanCode.layerOf_bin] at hzP
      rcases (TestingLogic.Testable.prodType_fixed_iff
          (HuffmanCode.shape_closure _) (HuffmanCode.shape_closure _)).mp hzP with
        rfl | ⟨u, v, rfl, hu, hv⟩
      · apply le_antisymm le_top
        have htest : Behavior.app (HuffmanCode.test codeShape) (Behavior.inl (Behavior.inr Top.top)) = Top.top := by
          have htt : Behavior.app (HuffmanCode.test codeShape) Top.top = Top.top :=
            HuffmanCode.test_top (root := codeShape) trivial
          rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
            TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
            codeShapeL, HuffmanCode.visitOf_sum,
            TestingLogic.Testable.branchTest_inr (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
            HuffmanCode.visitOf_bin,
            ← codeShapeL, ← codeShape,
            TestingLogic.Testable.prodTest_top_of htt htt]
        calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
          _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.inl (Behavior.inr Top.top))) ⊥ := by
              rw [htest]
          _ ≤ _ := hcast.2
      · have hbv : b ≤ v := by
          have h1 := Behavior.app_mono hleP (le_refl Behavior.falseSelector)
          simpa only [Behavior.pair_false_apply] using h1
        have htv_semi := (HuffmanCode.isTest codeShape).isSemi v
        have htv : Behavior.app (HuffmanCode.test codeShape) v = Top.top := by
          rcases htv_semi with hbot | hid | htop
          · exfalso
            have hcv : Behavior.app CODE v = v :=
              (HuffmanCode.cast_iff codeShape v).mpr ⟨hv, by rw [hbot, Behavior.bot_apply]; exact _root_.bot_le⟩
            have htop_v : Top.top ≤ v := by rw [← hb, ← hcv]; exact Behavior.app_mono le_rfl hbv
            have htop_t := Behavior.app_mono (le_refl (HuffmanCode.test codeShape)) htop_v
            rw [HuffmanCode.test_top (root := codeShape) trivial, hbot] at htop_t
            exact Behavior.bot_ne_top (le_bot_iff.mp htop_t).symm
          · exfalso
            have hcv : Behavior.app CODE v = v :=
              (HuffmanCode.cast_iff codeShape v).mpr ⟨hv, by rw [hid, Behavior.identity_apply]; exact _root_.bot_le⟩
            have htop_v : Top.top ≤ v := by rw [← hb, ← hcv]; exact Behavior.app_mono le_rfl hbv
            have htop_t := Behavior.app_mono (le_refl (HuffmanCode.test codeShape)) htop_v
            rw [HuffmanCode.test_top (root := codeShape) trivial, hid] at htop_t
            exact Completed.deterministic_not_top_le
              (Completed.deterministic_of_isNormal (Completed.isNormal_of_isNormalOp Completed.isNormalOp_identity))
              ((Completion.embed_le_iff _ _).mpr htop_t)
          · exact htop
        apply le_antisymm le_top
        have htest : Behavior.app (HuffmanCode.test codeShape) (Behavior.inl (Behavior.inr (Algebra.pair u v))) = Top.top := by
          rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
            TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
            codeShapeL, HuffmanCode.visitOf_sum,
            TestingLogic.Testable.branchTest_inr (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
            HuffmanCode.visitOf_bin,
            TestingLogic.Testable.prodTest, TestingLogic.testAnd_apply,
            TestingLogic.Testable.fieldTest_apply, TestingLogic.Testable.fieldTest_apply,
            Behavior.pair_false_apply,
            ← codeShapeL, ← codeShape, htv, Behavior.top_apply, sup_top_eq]
        calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
          _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape)
                (Behavior.inl (Behavior.inr (Algebra.pair u v)))) ⊥ := by rw [htest]
          _ ≤ _ := hcast.2
  · exfalso
    rw [hz] at hext
    have h1 := Behavior.app_mono (Behavior.app_mono hext (le_refl (Behavior.app (Algebra.denote .k) Top.top)))
      (le_refl (⊥ : Behavior))
    rw [Behavior.inl_apply, Behavior.k_apply, Behavior.inr_apply, Behavior.bot_apply] at h1
    exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm

private theorem testcode_bot_le_code_qapp_left (a b : Behavior) :
    Behavior.app (Behavior.app TESTCODE a) ⊥ ≤
      Behavior.app CODE (Behavior.app (Behavior.app QAPP a) b) := by
  have hsemi : Behavior.app rawSemi (Behavior.app TESTCODE a) = Behavior.app TESTCODE a := by
    have h := semi_testcode (embed a)
    simp only [Completion.app_embed] at h
    exact Completion.embedding.injective h
  rcases (TestingLogic.rawSemi_fixed_iff _).mp hsemi with hbot | hid | htop
  · rw [hbot, Behavior.bot_apply]; exact _root_.bot_le
  · rw [hid, Behavior.identity_apply]; exact _root_.bot_le
  · rw [htop, Behavior.top_apply]
    have hca : Behavior.app CODE a = Top.top := by
      have hidem : Behavior.app CODE (Behavior.app CODE a) = Behavior.app CODE a :=
        (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent a
      have hcast := ((HuffmanCode.cast_iff codeShape _).mp hidem).2
      rw [TESTCODE, HuffmanCode.TESTCODE, Behavior.comp_apply] at htop
      refine le_antisymm le_top ?_
      calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
        _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.app CODE a)) ⊥ := by rw [htop]
        _ ≤ _ := hcast
    exact (code_qapp_top_of_code_top_left hca).ge

private theorem testcode_bot_le_code_qapp_right (a b : Behavior) :
    Behavior.app (Behavior.app TESTCODE b) ⊥ ≤
      Behavior.app CODE (Behavior.app (Behavior.app QAPP a) b) := by
  have hsemi : Behavior.app rawSemi (Behavior.app TESTCODE b) = Behavior.app TESTCODE b := by
    have h := semi_testcode (embed b)
    simp only [Completion.app_embed] at h
    exact Completion.embedding.injective h
  rcases (TestingLogic.rawSemi_fixed_iff _).mp hsemi with hbot | hid | htop
  · rw [hbot, Behavior.bot_apply]; exact _root_.bot_le
  · rw [hid, Behavior.identity_apply]; exact _root_.bot_le
  · rw [htop, Behavior.top_apply]
    have hcb : Behavior.app CODE b = Top.top := by
      have hidem : Behavior.app CODE (Behavior.app CODE b) = Behavior.app CODE b :=
        (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent b
      have hcast := ((HuffmanCode.cast_iff codeShape _).mp hidem).2
      rw [TESTCODE, HuffmanCode.TESTCODE, Behavior.comp_apply] at htop
      refine le_antisymm le_top ?_
      calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
        _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.app CODE b)) ⊥ := by rw [htop]
        _ ≤ _ := hcast
    exact (code_qapp_top_of_code_top_right hcb).ge

theorem comp_code_app_qapp_eq_top {x : Completion} (hx : app (embed CODE) x = TOP) :
    comp (embed CODE) (app (embed QAPP) x) = TOP := by
  apply Completion.ext_app; intro y
  rw [Completion.comp_apply, Completion.top_apply]
  apply le_antisymm (Completion.le_embed_top _)
  have hle : app (app (embed TESTCODE) x) BOT ≤ app (embed CODE) (app (app (embed QAPP) x) y) := by
    approximate_completion
    exact testcode_bot_le_code_qapp_left _ _
  have htc : app (embed TESTCODE) x = TOP := by
    rw [← testcode_code, hx, testcode_top]
  rw [htc, Completion.top_apply] at hle
  exact hle

theorem comp_code_tran_qapp_eq_top {x : Completion} (hx : app (embed CODE) x = TOP) :
    comp (embed CODE) (app (app (embed (Algebra.denote .c)) (embed QAPP)) x) = TOP := by
  apply Completion.ext_app; intro y
  rw [Completion.comp_apply, Completion.top_apply]
  apply le_antisymm (Completion.le_embed_top _)
  have hle : app (app (embed TESTCODE) x) BOT ≤
      app (embed CODE) (app (app (app (embed (Algebra.denote .c)) (embed QAPP)) x) y) := by
    approximate_completion
    rw [c_app]
    exact testcode_bot_le_code_qapp_right _ _
  have htc : app (embed TESTCODE) x = TOP := by
    rw [← testcode_code, hx, testcode_top]
  rw [htc, Completion.top_apply] at hle
  exact hle

private theorem code_qjoin_top_of_code_top {a b : Behavior}
    (h : Behavior.app CODE a = Top.top ∨ Behavior.app CODE b = Top.top) :
    Behavior.app CODE (Behavior.app (Behavior.app QJOIN a) b) = Top.top := by
  rw [qjoin_pure]
  let z : Behavior := Behavior.app CODE (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair a b))))
  have hidem : Behavior.app CODE z = z :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
  have hcast := (HuffmanCode.cast_iff codeShape z).mp hidem
  have hext : Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair a b))) ≤ z :=
    (HuffmanCode.data (root := codeShape) trivial).isClosure.extensive _
  have hsh : Behavior.app (Behavior.app (HuffmanCode.layerOf codeShape) (HuffmanCode.shape codeShape)) z = z := by
    rw [← HuffmanCode.shape_unfold]; exact hcast.1
  rw [codeShape, HuffmanCode.layerOf_sum] at hsh
  rcases (TestingLogic.Testable.sumType_fixed_iff
      (HuffmanCode.layerOf_isClosure _ _) (HuffmanCode.layerOf_isClosure _ _)).mp hsh with
    htop | hbot | ⟨zL, hz, hzL⟩ | ⟨_, hz, _⟩
  · exact htop
  · exfalso
    rw [hbot] at hext
    have h1 := Behavior.app_mono (Behavior.app_mono hext (le_refl (Behavior.app (Algebra.denote .k) Top.top)))
      (le_refl (⊥ : Behavior))
    rw [Behavior.inl_apply, Behavior.k_apply, Behavior.bot_apply, Behavior.bot_apply] at h1
    exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
  · change z = Top.top
    rw [hz] at hext hcast ⊢
    have hleL : Behavior.inl (Behavior.inr (Algebra.pair a b)) ≤ zL := by
      have h1 := Behavior.app_mono (Behavior.app_mono hext (le_refl (Algebra.denote .identity))) (le_refl (⊥ : Behavior))
      simpa only [Behavior.inl_apply, Behavior.identity_apply] using h1
    rw [codeShapeL, HuffmanCode.layerOf_sum] at hzL
    rcases (TestingLogic.Testable.sumType_fixed_iff
        (HuffmanCode.layerOf_isClosure _ _) (HuffmanCode.layerOf_isClosure _ _)).mp hzL with
      rfl | rfl | ⟨zLL, rfl, hzLL⟩ | ⟨_, rfl, _⟩
    · apply le_antisymm le_top
      have htest : Behavior.app (HuffmanCode.test codeShape) (Behavior.inl Top.top) = Top.top := by
        rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
          TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
          codeShapeL, HuffmanCode.visitOf_sum, TestingLogic.Testable.branchTest_top]
      calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
        _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.inl Top.top)) ⊥ := by rw [htest]
        _ ≤ _ := hcast.2
    · exfalso
      have h1 := Behavior.app_mono (Behavior.app_mono hleL (le_refl (Behavior.app (Algebra.denote .k) Top.top)))
        (le_refl (⊥ : Behavior))
      rw [Behavior.inl_apply, Behavior.k_apply, Behavior.bot_apply, Behavior.bot_apply] at h1
      exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
    · have hleLL : Behavior.inr (Algebra.pair a b) ≤ zLL := by
        have h1 := Behavior.app_mono (Behavior.app_mono hleL (le_refl (Algebra.denote .identity))) (le_refl (⊥ : Behavior))
        simpa only [Behavior.inl_apply, Behavior.identity_apply] using h1
      rw [HuffmanCode.layerOf_sum] at hzLL
      rcases (TestingLogic.Testable.sumType_fixed_iff
          (HuffmanCode.layerOf_isClosure _ _) (HuffmanCode.layerOf_isClosure _ _)).mp hzLL with
        rfl | rfl | ⟨_, rfl, _⟩ | ⟨zP, rfl, hzP⟩
      · rw [← hz, ← hidem, hz]
        have h' := code_inl_inl_top
        simp only [Completion.app_embed] at h'
        exact Completion.embedding.injective h'
      · exfalso
        have h1 := Behavior.app_mono (Behavior.app_mono hleLL (le_refl (⊥ : Behavior)))
          (le_refl (Behavior.app (Algebra.denote .k) Top.top))
        rw [Behavior.inr_apply, Behavior.k_apply, Behavior.bot_apply, Behavior.bot_apply] at h1
        exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
      · exfalso
        have h1 := Behavior.app_mono (Behavior.app_mono hleLL (le_refl (⊥ : Behavior)))
          (le_refl (Behavior.app (Algebra.denote .k) Top.top))
        rw [Behavior.inr_apply, Behavior.k_apply, Behavior.inl_apply, Behavior.bot_apply] at h1
        exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
      · have hleP : Algebra.pair a b ≤ zP := by
          have h1 := Behavior.app_mono (Behavior.app_mono hleLL (le_refl (⊥ : Behavior)))
            (le_refl (Algebra.denote .identity))
          simpa only [Behavior.inr_apply, Behavior.identity_apply] using h1
        rw [HuffmanCode.layerOf_bin] at hzP
        rcases (TestingLogic.Testable.prodType_fixed_iff
            (HuffmanCode.shape_closure _) (HuffmanCode.shape_closure _)).mp hzP with
          rfl | ⟨u, v, rfl, hu, hv⟩
        · apply le_antisymm le_top
          have htest : Behavior.app (HuffmanCode.test codeShape)
              (Behavior.inl (Behavior.inl (Behavior.inr Top.top))) = Top.top := by
            have htt : Behavior.app (HuffmanCode.test codeShape) Top.top = Top.top :=
              HuffmanCode.test_top (root := codeShape) trivial
            rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
              TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
              codeShapeL, HuffmanCode.visitOf_sum,
              TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
              HuffmanCode.visitOf_sum,
              TestingLogic.Testable.branchTest_inr (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
              HuffmanCode.visitOf_bin,
              ← codeShapeL, ← codeShape,
              TestingLogic.Testable.prodTest_top_of htt htt]
          calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
            _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape)
                  (Behavior.inl (Behavior.inl (Behavior.inr Top.top)))) ⊥ := by rw [htest]
            _ ≤ _ := hcast.2
        · have hau : a ≤ u := by
            have h1 := Behavior.app_mono hleP (le_refl (Algebra.denote .k))
            simpa only [Behavior.pair_k_apply] using h1
          have hbv : b ≤ v := by
            have h1 := Behavior.app_mono hleP (le_refl Behavior.falseSelector)
            simpa only [Behavior.pair_false_apply] using h1
          have htest_top : Behavior.app (HuffmanCode.test codeShape)
              (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair u v)))) = Top.top := by
            rcases h with ha | hb
            · have htu : Behavior.app (HuffmanCode.test codeShape) u = Top.top := by
                rcases (HuffmanCode.isTest codeShape).isSemi u with hbot | hid | htop
                · exfalso
                  have hcu : Behavior.app CODE u = u :=
                    (HuffmanCode.cast_iff codeShape u).mpr ⟨hu, by rw [hbot, Behavior.bot_apply]; exact _root_.bot_le⟩
                  have htop_u : Top.top ≤ u := by rw [← ha, ← hcu]; exact Behavior.app_mono le_rfl hau
                  have htop_t := Behavior.app_mono (le_refl (HuffmanCode.test codeShape)) htop_u
                  rw [HuffmanCode.test_top (root := codeShape) trivial, hbot] at htop_t
                  exact Behavior.bot_ne_top (le_bot_iff.mp htop_t).symm
                · exfalso
                  have hcu : Behavior.app CODE u = u :=
                    (HuffmanCode.cast_iff codeShape u).mpr ⟨hu, by rw [hid, Behavior.identity_apply]; exact _root_.bot_le⟩
                  have htop_u : Top.top ≤ u := by rw [← ha, ← hcu]; exact Behavior.app_mono le_rfl hau
                  have htop_t := Behavior.app_mono (le_refl (HuffmanCode.test codeShape)) htop_u
                  rw [HuffmanCode.test_top (root := codeShape) trivial, hid] at htop_t
                  exact Completed.deterministic_not_top_le
                    (Completed.deterministic_of_isNormal (Completed.isNormal_of_isNormalOp Completed.isNormalOp_identity))
                    ((Completion.embed_le_iff _ _).mpr htop_t)
                · exact htop
              rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
                TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
                codeShapeL, HuffmanCode.visitOf_sum,
                TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
                HuffmanCode.visitOf_sum,
                TestingLogic.Testable.branchTest_inr (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
                HuffmanCode.visitOf_bin,
                TestingLogic.Testable.prodTest, TestingLogic.testAnd_apply,
                TestingLogic.Testable.fieldTest_apply, Behavior.pair_k_apply,
                ← codeShapeL, ← codeShape, htu, Behavior.top_apply, top_sup_eq]
            · have htv : Behavior.app (HuffmanCode.test codeShape) v = Top.top := by
                rcases (HuffmanCode.isTest codeShape).isSemi v with hbot | hid | htop
                · exfalso
                  have hcv : Behavior.app CODE v = v :=
                    (HuffmanCode.cast_iff codeShape v).mpr ⟨hv, by rw [hbot, Behavior.bot_apply]; exact _root_.bot_le⟩
                  have htop_v : Top.top ≤ v := by rw [← hb, ← hcv]; exact Behavior.app_mono le_rfl hbv
                  have htop_t := Behavior.app_mono (le_refl (HuffmanCode.test codeShape)) htop_v
                  rw [HuffmanCode.test_top (root := codeShape) trivial, hbot] at htop_t
                  exact Behavior.bot_ne_top (le_bot_iff.mp htop_t).symm
                · exfalso
                  have hcv : Behavior.app CODE v = v :=
                    (HuffmanCode.cast_iff codeShape v).mpr ⟨hv, by rw [hid, Behavior.identity_apply]; exact _root_.bot_le⟩
                  have htop_v : Top.top ≤ v := by rw [← hb, ← hcv]; exact Behavior.app_mono le_rfl hbv
                  have htop_t := Behavior.app_mono (le_refl (HuffmanCode.test codeShape)) htop_v
                  rw [HuffmanCode.test_top (root := codeShape) trivial, hid] at htop_t
                  exact Completed.deterministic_not_top_le
                    (Completed.deterministic_of_isNormal (Completed.isNormal_of_isNormalOp Completed.isNormalOp_identity))
                    ((Completion.embed_le_iff _ _).mpr htop_t)
                · exact htop
              rw [HuffmanCode.test_apply, codeShape, HuffmanCode.visitOf_sum,
                TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
                codeShapeL, HuffmanCode.visitOf_sum,
                TestingLogic.Testable.branchTest_inl (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
                HuffmanCode.visitOf_sum,
                TestingLogic.Testable.branchTest_inr (HuffmanCode.visitOf_isTest _ (HuffmanCode.isTest _)),
                HuffmanCode.visitOf_bin,
                TestingLogic.Testable.prodTest, TestingLogic.testAnd_apply,
                TestingLogic.Testable.fieldTest_apply, TestingLogic.Testable.fieldTest_apply,
                Behavior.pair_false_apply,
                ← codeShapeL, ← codeShape, htv, Behavior.top_apply, sup_top_eq]
          apply le_antisymm le_top
          calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
            _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape)
                  (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair u v))))) ⊥ := by rw [htest_top]
            _ ≤ _ := hcast.2
    · exfalso
      have h1 := Behavior.app_mono (Behavior.app_mono hleL (le_refl (Behavior.app (Algebra.denote .k) Top.top)))
        (le_refl (⊥ : Behavior))
      rw [Behavior.inl_apply, Behavior.k_apply, Behavior.inr_apply, Behavior.bot_apply] at h1
      exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm
  · exfalso
    rw [hz] at hext
    have h1 := Behavior.app_mono (Behavior.app_mono hext (le_refl (Behavior.app (Algebra.denote .k) Top.top)))
      (le_refl (⊥ : Behavior))
    rw [Behavior.inl_apply, Behavior.k_apply, Behavior.inr_apply, Behavior.bot_apply] at h1
    exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm

private theorem testcode_bot_le_code_qjoin_left (a b : Behavior) :
    Behavior.app (Behavior.app TESTCODE a) ⊥ ≤
      Behavior.app CODE (Behavior.app (Behavior.app QJOIN a) b) := by
  have hsemi : Behavior.app rawSemi (Behavior.app TESTCODE a) = Behavior.app TESTCODE a := by
    have h := semi_testcode (embed a)
    simp only [Completion.app_embed] at h
    exact Completion.embedding.injective h
  rcases (TestingLogic.rawSemi_fixed_iff _).mp hsemi with hbot | hid | htop
  · rw [hbot, Behavior.bot_apply]; exact _root_.bot_le
  · rw [hid, Behavior.identity_apply]; exact _root_.bot_le
  · rw [htop, Behavior.top_apply]
    have hca : Behavior.app CODE a = Top.top := by
      have hidem : Behavior.app CODE (Behavior.app CODE a) = Behavior.app CODE a :=
        (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent a
      have hcast := ((HuffmanCode.cast_iff codeShape _).mp hidem).2
      rw [TESTCODE, HuffmanCode.TESTCODE, Behavior.comp_apply] at htop
      refine le_antisymm le_top ?_
      calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
        _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.app CODE a)) ⊥ := by rw [htop]
        _ ≤ _ := hcast
    exact (code_qjoin_top_of_code_top (.inl hca)).ge

private theorem testcode_bot_le_code_qjoin_right (a b : Behavior) :
    Behavior.app (Behavior.app TESTCODE b) ⊥ ≤
      Behavior.app CODE (Behavior.app (Behavior.app QJOIN a) b) := by
  have hsemi : Behavior.app rawSemi (Behavior.app TESTCODE b) = Behavior.app TESTCODE b := by
    have h := semi_testcode (embed b)
    simp only [Completion.app_embed] at h
    exact Completion.embedding.injective h
  rcases (TestingLogic.rawSemi_fixed_iff _).mp hsemi with hbot | hid | htop
  · rw [hbot, Behavior.bot_apply]; exact _root_.bot_le
  · rw [hid, Behavior.identity_apply]; exact _root_.bot_le
  · rw [htop, Behavior.top_apply]
    have hcb : Behavior.app CODE b = Top.top := by
      have hidem : Behavior.app CODE (Behavior.app CODE b) = Behavior.app CODE b :=
        (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent b
      have hcast := ((HuffmanCode.cast_iff codeShape _).mp hidem).2
      rw [TESTCODE, HuffmanCode.TESTCODE, Behavior.comp_apply] at htop
      refine le_antisymm le_top ?_
      calc Top.top = Behavior.app Top.top (⊥ : Behavior) := (Behavior.top_apply _).symm
        _ = Behavior.app (Behavior.app (HuffmanCode.test codeShape) (Behavior.app CODE b)) ⊥ := by rw [htop]
        _ ≤ _ := hcast
    exact (code_qjoin_top_of_code_top (.inr hcb)).ge

theorem comp_code_app_qjoin_eq_top {x : Completion} (hx : app (embed CODE) x = TOP) :
    comp (embed CODE) (app (embed QJOIN) x) = TOP := by
  apply Completion.ext_app; intro y
  rw [Completion.comp_apply, Completion.top_apply]
  apply le_antisymm (Completion.le_embed_top _)
  have hle : app (app (embed TESTCODE) x) BOT ≤ app (embed CODE) (app (app (embed QJOIN) x) y) := by
    approximate_completion
    exact testcode_bot_le_code_qjoin_left _ _
  have htc : app (embed TESTCODE) x = TOP := by
    rw [← testcode_code, hx, testcode_top]
  rw [htc, Completion.top_apply] at hle
  exact hle

theorem comp_code_tran_qjoin_eq_top {x : Completion} (hx : app (embed CODE) x = TOP) :
    comp (embed CODE) (app (app (embed (Algebra.denote .c)) (embed QJOIN)) x) = TOP := by
  apply Completion.ext_app; intro y
  rw [Completion.comp_apply, Completion.top_apply]
  apply le_antisymm (Completion.le_embed_top _)
  have hle : app (app (embed TESTCODE) x) BOT ≤
      app (embed CODE) (app (app (app (embed (Algebra.denote .c)) (embed QJOIN)) x) y) := by
    approximate_completion
    rw [c_app]
    exact testcode_bot_le_code_qjoin_right _ _
  have htc : app (embed TESTCODE) x = TOP := by
    rw [← testcode_code, hx, testcode_top]
  rw [htc, Completion.top_apply] at hle
  exact hle

theorem not_inl_inl_top_le_codes : ¬ app INL (app INL TOP) ≤ embed CODES := by
  intro hle
  simp only [Completion.app_embed, Completion.embed_le_iff] at hle
  have hle' : Behavior.inl (Behavior.inl Top.top) ≤ CODES := hle
  let h1 : Behavior := Behavior.app (Algebra.denote .k) ⊥
  let h2 : Behavior := Behavior.app (Behavior.app (Algebra.denote .c)
    (Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .identity)) h1)) h1
  let h3 : Behavior := Behavior.app (Behavior.app (Algebra.denote .c)
    (Behavior.app (Behavior.app (Algebra.denote .c) (Algebra.denote .identity)) h2)) h1
  have h2_app (y : Behavior) : Behavior.app h2 y = Behavior.app (Behavior.app y h1) h1 := by
    dsimp only [h2]; rw [c_app, c_app, Behavior.identity_apply]
  have h3_app (x : Behavior) : Behavior.app h3 x = Behavior.app (Behavior.app x h2) h1 := by
    dsimp only [h3]; rw [c_app, c_app, Behavior.identity_apply]
  have hlhs : Behavior.app (Behavior.app (Behavior.inl (Behavior.inl Top.top)) h3) h1 = Top.top := by
    rw [Behavior.inl_apply, h3_app, Behavior.inl_apply, h2_app, Behavior.top_apply, Behavior.top_apply]
  have hcodes : CODES = QBOT ⊔ QTOP ⊔
      Behavior.app (Behavior.app QJOIN CODES) CODES ⊔
      Behavior.app (Behavior.app QAPP CODES) CODES ⊔
      Behavior.inr NORMALS := by
    have h := codes_unfold_eq
    simp only [Completion.app_embed, ← Completion.embed_sup] at h
    exact Completion.embedding.injective h
  have hrhs : Behavior.app (Behavior.app CODES h3) h1 = ⊥ := by
    rw [hcodes, qjoin_pure, qapp_pure]
    simp only [Behavior.sup_app]
    have hqbot : Behavior.app (Behavior.app QBOT h3) h1 = ⊥ := by
      rw [QBOT, Behavior.inl_apply, h3_app, Behavior.inl_apply, h2_app, Behavior.inl_apply,
        Behavior.k_apply]
    have hqtop : Behavior.app (Behavior.app QTOP h3) h1 = ⊥ := by
      rw [QTOP, Behavior.inl_apply, h3_app, Behavior.inl_apply, h2_app, Behavior.inl_apply,
        Behavior.k_apply]
    have hqjoin : Behavior.app (Behavior.app
        (Behavior.inl (Behavior.inl (Behavior.inr (Algebra.pair CODES CODES)))) h3) h1 = ⊥ := by
      rw [Behavior.inl_apply, h3_app, Behavior.inl_apply, h2_app, Behavior.inr_apply,
        Behavior.k_apply]
    have hqapp : Behavior.app (Behavior.app
        (Behavior.inl (Behavior.inr (Algebra.pair CODES CODES))) h3) h1 = ⊥ := by
      rw [Behavior.inl_apply, h3_app, Behavior.inr_apply, Behavior.k_apply]
    have hinr : Behavior.app (Behavior.app (Behavior.inr NORMALS) h3) h1 = ⊥ := by
      rw [Behavior.inr_apply, Behavior.k_apply]
    rw [hqbot, hqtop, hqjoin, hqapp, hinr]
    simp only [sup_idem]
  have hcontra : Top.top ≤ (⊥ : Behavior) := by
    rw [← hlhs, ← hrhs]
    exact Behavior.app_mono (Behavior.app_mono hle' le_rfl) le_rfl
  exact Behavior.bot_ne_top (le_bot_iff.mp hcontra).symm

theorem code_inr_top_of_basisNondet {x : Completion} (hx : IsBasisNondet x) :
    app (embed CODE) (app INR x) = TOP := by
  rw [eq_top_of_basisNondet hx]
  refine le_antisymm (Completion.le_embed_top _) ?_
  calc TOP = app (embed CODE) (app INR (embed (Algebra.denote .j))) := code_inr_j_top.symm
    _ ≤ app (embed CODE) (app INR TOP) :=
        Completion.app_mono le_rfl (Completion.app_mono le_rfl (Completion.le_embed_top _))

theorem code_inl_top_of_g1_g1_k_top {x : Completion}
    (hx : app (app (embed aConstructor)
      (app (embed GenericTypes.genStep1)
        (app (embed GenericTypes.genStep1) K))) x = TOP) :
    app (embed CODE) (app INL x) = TOP := by
  have hidem : app (embed CODE) (app (embed CODE) (app INL x)) = app (embed CODE) (app INL x) := by
    approximate_completion
    exact (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
  refine le_antisymm (Completion.le_embed_top _) ?_
  calc TOP = app (embed CODE) (app INL (app INL TOP)) := code_inl_inl_top.symm
    _ ≤ app (embed CODE) (app INL TOP) :=
        Completion.app_mono le_rfl (Completion.app_mono le_rfl (Completion.le_embed_top _))
    _ = app (embed CODE) (app INL (app (app (embed aConstructor)
          (app (embed GenericTypes.genStep1)
            (app (embed GenericTypes.genStep1) K))) x)) := by rw [hx]
    _ ≤ app (embed CODE) (app (embed CODE) (app INL x)) :=
        Completion.app_mono le_rfl (inl_g1_g1_k_le_code_inl x)
    _ = app (embed CODE) (app INL x) := hidem

theorem code_inl_inl_top_of_g1_g1_k_top {x : Completion}
    (hx : app (app (embed aConstructor)
      (app (embed GenericTypes.genStep1)
        (app (embed GenericTypes.genStep1) K))) x = TOP) :
    app (embed CODE) (app INL (app INL x)) = TOP := by
  have hidem : app (embed CODE) (app (embed CODE) (app INL (app INL x))) =
      app (embed CODE) (app INL (app INL x)) := by
    approximate_completion
    exact (HuffmanCode.data (root := codeShape) trivial).isClosure.idempotent _
  refine le_antisymm (Completion.le_embed_top _) ?_
  calc TOP = app (embed CODE) (app INL (app INL TOP)) := code_inl_inl_top.symm
    _ = app (embed CODE) (app INL (app INL (app (app (embed aConstructor)
          (app (embed GenericTypes.genStep1)
            (app (embed GenericTypes.genStep1) K))) x))) := by rw [hx]
    _ ≤ app (embed CODE) (app (embed CODE) (app INL (app INL x))) :=
        Completion.app_mono le_rfl (inl_inl_g1_g1_k_le_code_inl_inl x)
    _ = app (embed CODE) (app INL (app INL x)) := hidem

theorem codes_i_bot_le_sum_top :
    app (app (embed CODES) I) BOT ≤ app INL TOP ⊔ app INR TOP := by
  have hcodes : CODES = QBOT ⊔ QTOP ⊔
      Behavior.app (Behavior.app QJOIN CODES) CODES ⊔
      Behavior.app (Behavior.app QAPP CODES) CODES ⊔
      Behavior.inr NORMALS := by
    have h := codes_unfold_eq
    simp only [Completion.app_embed, ← Completion.embed_sup] at h
    exact Completion.embedding.injective h
  simp only [Completion.app_embed, ← Completion.embed_sup, Completion.embed_le_iff]
  rw [hcodes, qjoin_pure, qapp_pure]
  simp only [QBOT, QTOP, Behavior.sup_app, Behavior.inl_apply, Behavior.inr_apply,
    Behavior.identity_apply, Behavior.bot_apply, sup_bot_eq, sup_le_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (Behavior.app_mono le_rfl le_top).trans le_sup_left
  · exact (Behavior.app_mono le_rfl le_top).trans le_sup_left
  · exact (Behavior.app_mono le_rfl le_top).trans le_sup_left
  · exact (Behavior.app_mono le_rfl le_top).trans le_sup_right

theorem codes_app_bot_le (x : Completion) :
    app (app (embed CODES) x) BOT ≤ app x (app (app (embed CODES) I) BOT) := by
  have hle := Completion.app_mono (Completion.app_mono codes_le_split (le_refl x)) (le_refl BOT)
  refine hle.trans ?_
  approximate_completion
  rw [Behavior.sup_app, Behavior.sup_app]
  change Behavior.app (Behavior.app (Behavior.inl _) _) _ ⊔
    Behavior.app (Behavior.app (Behavior.inr _) _) _ ≤ _
  rw [Behavior.inl_apply, Behavior.inr_apply, Behavior.bot_apply, sup_bot_eq]

theorem codes_bot_app_le (y : Completion) :
    app (app (embed CODES) BOT) y ≤ app y (embed NORMALS) := by
  have hle := Completion.app_mono (Completion.app_mono codes_le_split (le_refl BOT)) (le_refl y)
  refine hle.trans ?_
  approximate_completion
  rw [Behavior.sup_app, Behavior.sup_app]
  change Behavior.app (Behavior.app (Behavior.inl _) _) _ ⊔
    Behavior.app (Behavior.app (Behavior.inr _) _) _ ≤ _
  rw [Behavior.inl_apply, Behavior.inr_apply, Behavior.bot_apply, bot_sup_eq]

/-! ## `oracle.theory` completed laws -/

theorem closed_win : Completed.Closed WIN := CompletedHuffmanGame.closed_win codeShape
theorem closed_qwin : Completed.Closed QWIN := CompletedHuffmanGame.closed_qwin codeShape
theorem closed_testwin : Completed.Closed TESTWIN := CompletedHuffmanGame.closed_testwin codeShape
theorem step_eq_comp : embed STEP = comp BOOX (embed RUN) :=
  CompletedHuffmanGame.step_eq_comp codeShapeL codeShapeR
theorem run_eq_subs :
    embed RUN = app (app (embed (Algebra.denote .s)) (embed TESTCODE))
      (comp (embed EVAL) (embed CODE)) :=
  CompletedHuffmanGame.run_eq_subs codeShapeL codeShapeR
theorem additive_win : Completed.additive WIN :=
  CompletedHuffmanGame.additive_win codeShapeL codeShapeR
theorem additive_qwin : Completed.additive QWIN :=
  CompletedHuffmanGame.additive_qwin codeShapeL codeShapeR
theorem win_bot : app WIN BOT = BOT := CompletedHuffmanGame.win_bot codeShapeL codeShapeR
theorem qwin_bot : app QWIN BOT = BOT := CompletedHuffmanGame.qwin_bot codeShapeL codeShapeR
theorem boox_win : app BOOX WIN = WIN := CompletedHuffmanGame.boox_win codeShapeL codeShapeR
theorem boox_qwin : app BOOX QWIN = QWIN := CompletedHuffmanGame.boox_qwin codeShapeL codeShapeR
theorem win_le_box_top : WIN ≤ app BOX TOP :=
  CompletedHuffmanGame.win_le_box_top codeShapeL codeShapeR
theorem qwin_le_box_pair_top : QWIN ≤ app BOX (app (app PAIR TOP) TOP) :=
  CompletedHuffmanGame.qwin_le_box_pair_top codeShapeL codeShapeR
theorem not_top_le_qwin : ¬ TOP ≤ QWIN :=
  CompletedHuffmanGame.not_top_le_qwin codeShapeL codeShapeR
theorem win_step_le_qwin : app WIN (embed STEP) ≤ QWIN :=
  CompletedHuffmanGame.win_step_le_qwin codeShapeL codeShapeR
theorem win_comp_code (x : Completion) : app WIN (comp x (embed CODE)) = app WIN x :=
  CompletedHuffmanGame.win_comp_code codeShapeL codeShapeR x
theorem le_win_of_boox_step (x : Completion) (h : app (app BOOX x) (embed STEP) ≤ QWIN) :
    x ≤ WIN := (CompletedHuffmanGame.game_rule codeShapeL codeShapeR x).mpr h
theorem step_le_qwin_of_box_le_win (x : Completion) (h : app BOX x ≤ WIN) :
    app (embed STEP) x ≤ QWIN := (CompletedHuffmanGame.boxed codeShapeL codeShapeR x).mp h
theorem box_le_win_of_step_le_qwin (x : Completion) (h : app (embed STEP) x ≤ QWIN) :
    app BOX x ≤ WIN := (CompletedHuffmanGame.boxed codeShapeL codeShapeR x).mpr h
theorem step_code (x : Completion) : app (embed STEP) (app (embed CODE) x) = app (embed STEP) x :=
  CompletedHuffmanGame.step_code codeShapeL codeShapeR x
theorem testwin_code (x : Completion) : app TESTWIN (app (embed CODE) x) = app TESTWIN x :=
  CompletedHuffmanGame.testwin_code_cast codeShapeL codeShapeR x
theorem step_apply (x : Completion) : app (embed STEP) x = app BOOX (app (embed RUN) x) :=
  CompletedHuffmanGame.step_apply codeShapeL codeShapeR x
theorem run_apply' (x : Completion) :
    app (embed RUN) x = app (app (embed TESTCODE) x) (app (embed EVAL) (app (embed CODE) x)) :=
  CompletedHuffmanGame.run_eq codeShapeL codeShapeR x
theorem step_bot : app (embed STEP) BOT = BOT :=
  CompletedHuffmanGame.step_bot codeShapeL codeShapeR
theorem testwin_bot : app TESTWIN BOT = BOT :=
  CompletedHuffmanGame.testwin_bot codeShapeL codeShapeR
theorem semi_testwin (x : Completion) : app SEMI (app TESTWIN x) = app TESTWIN x :=
  CompletedHuffmanGame.semi_testwin codeShapeL codeShapeR x
theorem testwin_le_testcode (x : Completion) : app TESTWIN x ≤ app (embed TESTCODE) x :=
  CompletedHuffmanGame.testwin_le_testcode codeShapeL codeShapeR x
theorem step_eq_top_of_code_top (x : Completion) (h : app (embed CODE) x = TOP) :
    app (embed STEP) x = TOP := (CompletedHuffmanGame.rejected codeShapeL codeShapeR h).1
theorem testwin_eq_top_of_code_top (x : Completion) (h : app (embed CODE) x = TOP) :
    app TESTWIN x = TOP := (CompletedHuffmanGame.rejected codeShapeL codeShapeR h).2
theorem step_eq_top_of_run_not_le_box_top (x : Completion)
    (h : ¬ app (embed RUN) x ≤ app BOX TOP) : app (embed STEP) x = TOP :=
  CompletedHuffmanGame.step_eq_top_of_run_not_le_box_top codeShapeL codeShapeR x h
theorem testwin_eq_testcode_of_box_le_win (x : Completion) (h : app BOX x ≤ WIN) :
    app TESTWIN x = app (embed TESTCODE) x :=
  CompletedHuffmanGame.testwin_eq_testcode_of_box_le_win codeShapeL codeShapeR x h
theorem testwin_le_identity_of_box_le_win (x : Completion) (h : app BOX x ≤ WIN) :
    app TESTWIN x ≤ I :=
  CompletedHuffmanGame.testwin_le_identity_of_box_le_win codeShapeL codeShapeR x h
theorem box_le_win_of_testwin (x : Completion)
    (h1 : app (embed TESTCODE) x ≤ app TESTWIN x) (h2 : app TESTWIN x ≤ I) :
    app BOX x ≤ WIN :=
  CompletedHuffmanGame.box_le_win_of_testwin codeShapeL codeShapeR x h1 h2
theorem choice_le_join (x y : Completion)
    (hcx : app (embed CODE) x = x) (hvx : app (embed TESTCODE) x = I)
    (hcy : app (embed CODE) y = y) (hvy : app (embed TESTCODE) y = I)
    (hp : app BOX (app (app PAIR x) y) ≤ QWIN) :
    I ≤ app TESTWIN x ⊔ app TESTWIN y :=
  CompletedHuffmanGame.choice_le_join codeShapeL codeShapeR x y hcx hvx hcy hvy hp
theorem pair_le_qwin_of_join (x y : Completion)
    (hcx : app (embed CODE) x = x) (hvx : app (embed TESTCODE) x = I)
    (hcy : app (embed CODE) y = y) (hvy : app (embed TESTCODE) y = I)
    (hj : I ≤ app TESTWIN x ⊔ app TESTWIN y) :
    app BOX (app (app PAIR x) y) ≤ QWIN :=
  CompletedHuffmanGame.pair_le_qwin_of_join codeShapeL codeShapeR x y hcx hvx hcy hvy hj

theorem testwin_qjoin {x y : Completion}
    (hcx : app (embed CODE) x = x) (hvx : app (embed TESTCODE) x = I)
    (hcy : app (embed CODE) y = y) (hvy : app (embed TESTCODE) y = I) :
    app TESTWIN (app (app (embed QJOIN) x) y) = app (app TESTWIN x) (app TESTWIN y) := by
  obtain ⟨t, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcx hvx
  obtain ⟨u, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcy hvy
  rw [Completion.app_embed, Completion.app_embed, qjoin_pure]
  exact CompletedHuffmanGame.testwin_join_val codeShapeL codeShapeR t u (valQJoin t u)
    (Behavior.j_apply t.denote u.denote)

/-! ## `ENUMCODE` completed laws -/

theorem closed_enumcode : Completed.Closed (embed ENUMCODE) :=
  Completed.closed_embed ENUMCODE

theorem enumcode_le_iff (f z : Completion) :
    app (embed ENUMCODE) f ≤ z ↔ ∀ t : HuffmanCode.CodeTerm codeShape, app f (embed t.code) ≤ z := by
  constructor
  · intro h t
    rw [Completion.app_left]
    refine iSup_le fun b => ?_
    have hb : embed (Behavior.app ENUMCODE b.val) ≤ z :=
      (Completion.embed_app_le le_rfl b.property).trans h
    exact (HuffmanCode.enum_le codeShape b.val z).mp hb t
  · intro h
    rw [Completion.app_right]
    refine iSup_le fun b => ?_
    exact (HuffmanCode.enum_le codeShape b.val z).mpr fun t =>
      (Completion.embed_app_le b.property le_rfl).trans (h t)

theorem additive_enumcode : Completed.additive (embed ENUMCODE) := by
  intro f g
  refine le_antisymm ?_ (sup_le (Completion.app_mono le_rfl le_sup_left)
    (Completion.app_mono le_rfl le_sup_right))
  refine (enumcode_le_iff (f ⊔ g) _).mpr fun t => ?_
  rw [Completion.sup_app]
  exact sup_le_sup ((enumcode_le_iff f _).mp le_rfl t) ((enumcode_le_iff g _).mp le_rfl t)

theorem enumcode_bot : app (embed ENUMCODE) BOT = BOT :=
  le_antisymm ((enumcode_le_iff BOT BOT).mpr fun _ => by rw [Completion.bot_apply])
    (Completion.embed_bot_le _)

theorem enumcode_top : app (embed ENUMCODE) TOP = TOP :=
  le_antisymm (Completion.le_embed_top _) <|
    calc TOP = app TOP (embed valQBot.code) := (Completion.top_apply _).symm
      _ ≤ app (embed ENUMCODE) TOP := (enumcode_le_iff TOP _).mp le_rfl valQBot

theorem enumcode_id_le_codes : app (embed ENUMCODE) I ≤ embed CODES :=
  (enumcode_le_iff I (embed CODES)).mpr fun t => by
    rw [Completion.identity_apply, Completion.embed_le_iff]
    exact HuffmanCode.val_code_le_CODES t

theorem code_eq_top_of_app_inr_bot_bot {x y : Completion}
    (h : app (app (app x (app INR y)) BOT) BOT = TOP) :
    app (embed CODE) x = TOP := by
  refine le_antisymm (Completion.le_embed_top _) ?_
  have hsum : app (embed sumCast) x = TOP := by
    refine le_antisymm (Completion.le_embed_top _) ?_
    by_contra hnt
    have hnot : ∀ b : Completion.Below x, Behavior.app sumCast b.val ≠ ⊤ := by
      intro b htop
      exact hnt <| (congrArg embed htop).ge.trans (Completion.embed_app_le le_rfl b.property)
    have hle : ∀ b : Completion.Below x,
        Behavior.app (Behavior.app (Behavior.app b.val (Behavior.inr (Top.top : Behavior))) ⊥) ⊥ ≤ ⊥ := by
      intro b
      have hb : b.val ≤ Behavior.app sumCast b.val := sumCast_extensive b.val
      rcases (sumCast_fixed_iff _).mp (sumCast_idempotent b.val) with
        htop | ⟨u, hu⟩ | ⟨u, hu⟩ | hbot
      · exact (hnot b htop).elim
      · refine (Behavior.app_mono (Behavior.app_mono (Behavior.app_mono hb le_rfl) le_rfl) le_rfl).trans ?_
        rw [hu, Behavior.inl_apply, Behavior.inr_apply, Behavior.bot_apply]
      · refine (Behavior.app_mono (Behavior.app_mono (Behavior.app_mono hb le_rfl) le_rfl) le_rfl).trans ?_
        rw [hu, Behavior.inr_apply, Behavior.bot_apply, Behavior.bot_apply]
      · refine (Behavior.app_mono (Behavior.app_mono (Behavior.app_mono hb le_rfl) le_rfl) le_rfl).trans ?_
        rw [hbot, Behavior.bot_apply, Behavior.bot_apply, Behavior.bot_apply]
    have happ_iSup (f : Completion.Below x → Behavior) (hf : Directed (· ≤ ·) f) (c : Behavior) :
        app (⨆ b, embed (f b)) (embed c) = ⨆ b, embed (Behavior.app (f b) c) := by
      have hconst : embed c = ⨆ _ : Unit, embed c := iSup_const.symm
      rw [hconst, Completion.app_iSup_embed f (fun _ => c) hf (fun _ _ => ⟨(), le_rfl, le_rfl⟩)]
      simp only [iSup_const]
    have h1 : Directed (· ≤ ·) (fun b : Completion.Below x => b.val) := Completion.below_directed x
    have h2 : Directed (· ≤ ·) (fun b : Completion.Below x =>
        Behavior.app b.val (Behavior.app (Algebra.denote .inr) (Top.top : Behavior))) := fun a b =>
      let ⟨c, ha, hb⟩ := h1 a b; ⟨c, Behavior.app_mono ha le_rfl, Behavior.app_mono hb le_rfl⟩
    have h3 : Directed (· ≤ ·) (fun b : Completion.Below x =>
        Behavior.app (Behavior.app b.val
          (Behavior.app (Algebra.denote .inr) (Top.top : Behavior))) ⊥) := fun a b =>
      let ⟨c, ha, hb⟩ := h2 a b; ⟨c, Behavior.app_mono ha le_rfl, Behavior.app_mono hb le_rfl⟩
    have htop_le : TOP ≤ BOT := by
      calc TOP = app (app (app x (app INR y)) BOT) BOT := h.symm
        _ ≤ app (app (app x (app INR TOP)) BOT) BOT :=
            Completion.app_mono (Completion.app_mono (Completion.app_mono le_rfl
              (Completion.app_mono le_rfl (Completion.le_embed_top y))) le_rfl) le_rfl
        _ ≤ BOT := by
            conv_lhs => rw [← Completion.iSup_embed_below x]
            rw [Completion.app_embed, happ_iSup _ h1, happ_iSup _ h2, happ_iSup _ h3]
            exact iSup_le fun b => (Completion.embed_le_iff _ _).mpr (hle b)
    exact Completed.not_top_bot htop_le
  calc TOP = app (embed sumCast) x := hsum.symm
    _ ≤ app (embed CODE) x := Completion.app_mono ((Completion.embed_le_iff _ _).mpr <|
          (sumCast_le_shape_sum codeShapeL codeShapeR _).trans
            ((HuffmanCode.shape_unfold codeShape).symm.le.trans (shape_le_code codeShape))) le_rfl

theorem enumcode_code : app (embed ENUMCODE) (embed CODE) = app (embed ENUMCODE) I := by
  refine le_antisymm ?_ ?_
  · refine (enumcode_le_iff (embed CODE) _).mpr fun t => ?_
    have hct : app (embed CODE) (embed t.code) = embed t.code :=
      CompletedHuffmanGame.code_val codeShapeL codeShapeR t
    rw [hct]
    exact (Completion.identity_apply (embed t.code)).symm.trans_le
      ((enumcode_le_iff I _).mp le_rfl t)
  · refine (enumcode_le_iff I _).mpr fun t => ?_
    have hct : app (embed CODE) (embed t.code) = embed t.code :=
      CompletedHuffmanGame.code_val codeShapeL codeShapeR t
    rw [Completion.identity_apply, ← hct]
    exact (enumcode_le_iff (embed CODE) _).mp le_rfl t

theorem enumcode_code_le_codes : app (embed ENUMCODE) (embed CODE) ≤ embed CODES :=
  enumcode_code.le.trans enumcode_id_le_codes

theorem enumcode_testcode : app (embed ENUMCODE) (embed TESTCODE) = I := by
  refine le_antisymm ?_ ?_
  · exact (enumcode_le_iff (embed TESTCODE) I).mpr fun t =>
      (CompletedHuffmanGame.testcode_val codeShapeL codeShapeR t).le
  · calc I = app (embed TESTCODE) (embed valQBot.code) :=
          (CompletedHuffmanGame.testcode_val codeShapeL codeShapeR valQBot).symm
      _ ≤ app (embed ENUMCODE) (embed TESTCODE) :=
          (enumcode_le_iff (embed TESTCODE) _).mp le_rfl valQBot

theorem enumcode_eval : app (embed ENUMCODE) (embed EVAL) = TOP :=
  le_antisymm (Completion.le_embed_top _) <|
    calc TOP = app (embed EVAL) (embed valQTop.code) :=
          (CompletedHuffmanGame.eval_val codeShapeL codeShapeR valQTop).symm
      _ ≤ app (embed ENUMCODE) (embed EVAL) :=
          (enumcode_le_iff (embed EVAL) _).mp le_rfl valQTop

theorem enumcode_k_apply (x : Completion) : app (embed ENUMCODE) (app K x) = x := by
  refine le_antisymm ?_ ?_
  · exact (enumcode_le_iff (app K x) x).mpr fun _ => by rw [Completion.k_apply]
  · calc x = app (app K x) (embed valQBot.code) := (Completion.k_apply x _).symm
      _ ≤ app (embed ENUMCODE) (app K x) := (enumcode_le_iff (app K x) _).mp le_rfl valQBot

theorem comp_enumcode_k : comp (embed ENUMCODE) K = I := by
  apply Completion.ext_app; intro x
  rw [Completion.comp_apply, Completion.identity_apply, enumcode_k_apply]

theorem not_top_le_enumcode : ¬ TOP ≤ embed ENUMCODE := by
  intro h
  have hb := Completion.app_mono h (le_refl BOT)
  rw [Completion.top_apply, enumcode_bot] at hb
  exact Completed.not_top_bot hb

theorem ci_le_enumcode {c : Completion} (hc : IsCode c) : app BOX c ≤ embed ENUMCODE := by
  obtain ⟨t, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hc.1 hc.2
  apply Completion.le_of_app_le; intro f
  have hbox : app (app BOX (embed t.code)) f = app f (embed t.code) := by
    approximate_completion
    exact Behavior.box_apply _ _
  rw [hbox]
  exact (enumcode_le_iff f _).mp le_rfl t

theorem app_enumcode_id_eq_enumcode {f : Completion} (hf : Completed.additive f) :
    app f (app (embed ENUMCODE) I) = app (embed ENUMCODE) f := by
  apply le_antisymm
  · let FSet := { S : Finset (HuffmanCode.CodeTerm codeShape) // S.Nonempty }
    let g : FSet → Behavior := fun S => S.val.sup' S.property (fun t => t.code)
    have hdir : Directed (· ≤ ·) g := by
      intro S T
      classical
      refine ⟨⟨S.val ∪ T.val, S.property.mono Finset.subset_union_left⟩, ?_, ?_⟩
      · exact Finset.sup'_le S.property _ fun t ht =>
          Finset.le_sup' (fun t => t.code) (Finset.mem_union_left _ ht)
      · exact Finset.sup'_le T.property _ fun t ht =>
          Finset.le_sup' (fun t => t.code) (Finset.mem_union_right _ ht)
    have hne : Nonempty FSet := ⟨⟨{valQBot}, Finset.singleton_nonempty _⟩⟩
    have hsup : app (embed ENUMCODE) I = ⨆ S : FSet, embed (g S) := by
      apply le_antisymm
      · refine (enumcode_le_iff I _).mpr fun t => ?_
        rw [Completion.identity_apply]
        exact le_iSup_of_le ⟨{t}, Finset.singleton_nonempty t⟩ (by simp [g])
      · refine iSup_le fun S => ?_
        have hle : embed (g S) = S.val.sup' S.property (embed ∘ fun t => t.code) :=
          Finset.apply_sup'_eq_sup'_comp S.property embed
            (fun a b => Completion.embed_sup a b)
        rw [hle]
        refine Finset.sup'_le S.property _ fun t _ => ?_
        change embed t.code ≤ app (embed ENUMCODE) I
        rw [← Completion.identity_apply (embed t.code)]
        exact (enumcode_le_iff I _).mp le_rfl t
    conv_lhs =>
      rw [hsup, ← Completion.iSup_embed_below f,
        Completion.app_iSup_embed _ _ (Completion.below_directed f) hdir]
    refine iSup_le fun b => iSup_le fun S => ?_
    have hstep : embed (Behavior.app b.val (g S)) ≤ app f (embed (g S)) :=
      Completion.embed_app_le b.property le_rfl
    refine hstep.trans ?_
    have hle : embed (g S) = S.val.sup' S.property (embed ∘ fun t => t.code) :=
      Finset.apply_sup'_eq_sup'_comp S.property embed
        (fun a b => Completion.embed_sup a b)
    rw [hle, Finset.apply_sup'_eq_sup'_comp S.property (app f) hf]
    exact Finset.sup'_le S.property _ fun t _ => (enumcode_le_iff f _).mp le_rfl t
  · refine (enumcode_le_iff f _).mpr fun t => ?_
    exact Completion.app_mono le_rfl
      ((Completion.identity_apply (embed t.code)).symm.trans_le ((enumcode_le_iff I _).mp le_rfl t))

theorem not_codes_le_enumcode_id : ¬ embed CODES ≤ app (embed ENUMCODE) I := by
  intro hle
  let h := app BOX (comp K (embed TESTCODE))
  let g := app (app (embed (Algebra.denote .c))
    (app (app (embed (Algebra.denote .c)) I) BOT)) h
  have hg_apply (u : Completion) : app g u = app (app u BOT) h := by
    rw [Completion.tran_apply, Completion.tran_apply, Completion.identity_apply]
  have hh_pair (a b : Completion) :
      app h (app (app (embed (Algebra.denote .pair)) a) b) = app (embed TESTCODE) a := by
    have hbox : ∀ x f : Completion, app (app BOX x) f = app f x := by
      intro x f; approximate_completion; exact Behavior.box_apply _ _
    have hpair : ∀ x y f : Completion,
        app (app (app (embed (Algebra.denote .pair)) x) y) f = app (app f x) y := by
      intro x y f; approximate_completion; exact Behavior.pair_apply _ _ _
    rw [hbox, hpair, Completion.comp_apply, Completion.k_apply]
  have hinl (x a b : Completion) : app (app (app INL x) a) b = app a x := by
    approximate_completion; exact Behavior.inl_apply _ _ _
  have hinr (x a b : Completion) : app (app (app INR x) a) b = app b x := by
    approximate_completion; exact Behavior.inr_apply _ _ _
  have hterm (t : HuffmanCode.CodeTerm codeShape) :
      app (app (embed t.code) g) BOT ≤ I := by
    cases t with
    | inl t1 =>
      cases t1 with
      | inl t2 =>
        simp only [HuffmanCode.Val.code, Behavior.inl, ← Completion.app_embed]
        rw [hinl, hg_apply, hinl, Completion.bot_apply]
        exact Completion.embed_bot_le _
      | inr t2 =>
        cases t2 with
        | bin _ a b =>
          simp only [HuffmanCode.Val.code, Behavior.inl, Behavior.inr, Algebra.pair,
            ← Completion.app_embed]
          rw [hinl, hg_apply, hinr]
          have hp : embed (Algebra.app (Algebra.app (Algebra.denote Term.pair) a.code) b.code) =
              app (app (embed (Algebra.denote Term.pair)) (embed a.code)) (embed b.code) := by
            rw [Completion.app_embed, Completion.app_embed]; rfl
          rw [hp, hh_pair]
          exact (CompletedHuffmanGame.testcode_val codeShapeL codeShapeR a).le
    | inr t1 =>
      simp only [HuffmanCode.Val.code, Behavior.inr, ← Completion.app_embed]
      rw [hinr, Completion.bot_apply]
      exact Completion.embed_bot_le _
  have hcodes : TOP ≤ app (app (embed CODES) g) BOT := by
    have hqapp : app (app (embed QAPP) (embed CODES)) (embed CODES) ≤ embed CODES := by
      conv_rhs => rw [codes_unfold_eq]
      exact le_sup_right.trans le_sup_left
    calc TOP = app (embed TESTCODE) (embed CODES) := testcode_codes_top.symm
      _ = app h (app (app (embed (Algebra.denote .pair)) (embed CODES)) (embed CODES)) :=
            (hh_pair _ _).symm
      _ = app (app (app (app (embed QAPP) (embed CODES)) (embed CODES)) g) BOT := by
            rw [qapp_apply, hinl, hg_apply, hinr]
      _ ≤ app (app (embed CODES) g) BOT :=
            Completion.app_mono (Completion.app_mono hqapp le_rfl) le_rfl
  have henum : app (app (app (embed ENUMCODE) I) g) BOT ≤ I := by
    have hadd : Completed.additive (app (app (embed (Algebra.denote .c))
        (app (app (embed (Algebra.denote .c)) I) g)) BOT) := by
      intro x y
      rw [Completion.tran_apply, Completion.tran_apply, Completion.identity_apply,
        Completion.tran_apply, Completion.tran_apply, Completion.identity_apply,
        Completion.tran_apply, Completion.tran_apply, Completion.identity_apply,
        Completion.sup_app, Completion.sup_app]
    have heq := app_enumcode_id_eq_enumcode hadd
    rw [Completion.tran_apply, Completion.tran_apply, Completion.identity_apply] at heq
    rw [heq]
    refine (enumcode_le_iff _ _).mpr fun t => ?_
    rw [Completion.tran_apply, Completion.tran_apply, Completion.identity_apply]
    exact hterm t
  have htop_le : TOP ≤ BOT := by
    have hti : TOP ≤ I := hcodes.trans
      ((Completion.app_mono (Completion.app_mono hle le_rfl) le_rfl).trans henum)
    have hbot := Completion.app_mono hti (le_refl BOT)
    rwa [Completion.top_apply, Completion.identity_apply] at hbot
  exact Completed.not_top_bot htop_le

end Hstar.Pomagma.CompletedHybridCodes
