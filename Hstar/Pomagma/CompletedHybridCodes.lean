module

public import Hstar.Pomagma.CompletedHuffmanGame
import Hstar.Oracle.CompletedLimits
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

theorem code_inr_literal {x : Completion} (hx : IsLiteral x) :
    app (embed CODE) (app INR x) = app INR x :=
  let ⟨i, hi⟩ := hx
  hi ▸ CompletedHuffmanGame.code_inr_literal codeShapeL 3 Hstar.Oracle.BohmSeparation.ikfLiteralBasis i

theorem testcode_inr_literal {x : Completion} (hx : IsLiteral x) :
    app (embed TESTCODE) (app INR x) = I :=
  let ⟨i, hi⟩ := hx
  hi ▸ CompletedHuffmanGame.testcode_inr_literal codeShapeL 3 Hstar.Oracle.BohmSeparation.ikfLiteralBasis i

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

end Hstar.Pomagma.CompletedHybridCodes
