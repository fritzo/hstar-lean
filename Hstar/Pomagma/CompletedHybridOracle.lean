module

public import Hstar.Oracle.HybridQLess
public import Hstar.Pomagma.CompletedHybridCodes
import Hstar.Div
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits

/-! # Completed OLESS and QLESS axioms on static hybrid Literal-Huffman codes

Instantiates `Hstar.Oracle.HybridQLess` on `CompletedHybridCodes.codeShape`
(`QBOT`, `QTOP`, `QJOIN`, `QAPP`, and literal normal forms `APP INR x`), defines
the flat comparison specialization `QLESS` via `OLESS`, and exports all completed
axioms for `pomagma/theory/oracle.theory`.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedHybridOracle

open Hstar Hstar.Observation Hstar.Observation.Behavior
open Hstar.ClosedLambda
open Hstar.Pomagma Hstar.Pomagma.CompletedHybridCodes
open Completion (embed app)

local notation "ap" => Behavior.app
local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "SEMI" => embed Behavior.rawSemi
local notation "S" => HuffmanCode.CodeShape.sum codeShapeL codeShapeR

/-! ## Definitions of `OLESS` and `QLESS` -/

abbrev OLESS : Completion := Hstar.Oracle.HybridQLess.OLESS S

/-- Pure wrapper defining `QLESS` from `OLESS`, guarded by `TESTCODE` in both
arguments so strictness, `SEMI`-typing, and `CODE`-invariance hold uniformly. -/
def qlessWrap : Behavior :=
  lam3 (cst rawSemi ⋆
    ((cst TESTCODE ⋆ v1) ⋆
      ((cst TESTCODE ⋆ v0) ⋆
        (v2 ⋆ (cst CODE ⋆ v1) ⋆
          (cst QAPP ⋆ (cst (Algebra.denote .inr) ⋆ cst (Algebra.denote .k)) ⋆ (cst CODE ⋆ v0))))))

theorem qlessWrap_apply (o x y : Behavior) :
    ap (ap (ap qlessWrap o) x) y =
      ap rawSemi (ap (ap TESTCODE x) (ap (ap TESTCODE y)
        (ap (ap o (ap CODE x)) (ap (ap QAPP (Behavior.inr (Algebra.denote .k))) (ap CODE y))))) := by
  unfold qlessWrap; beta

/-- Flat comparison oracle `QLESS` on hybrid structural codes. -/
def QLESS : Completion := app (embed qlessWrap) OLESS

/-! ## Closedness -/

theorem closed_oless : Completed.Closed OLESS :=
  Hstar.Oracle.HybridQLess.closed_oless S

theorem closed_qless : Completed.Closed QLESS :=
  Completed.closed_app (Completed.closed_embed qlessWrap) closed_oless

/-! ## Canonical code helpers for `I`, `K`, `QBOT`, `QTOP`, `QAPP` -/

private def valI : HuffmanCode.CodeTerm S :=
  .inr (.literal Hstar.Oracle.BohmSeparation.ikfLiteralBasis ⟨0, by decide⟩)

private def valK : HuffmanCode.CodeTerm S :=
  .inr (.literal Hstar.Oracle.BohmSeparation.ikfLiteralBasis ⟨1, by decide⟩)

private def valQApp (t u : HuffmanCode.CodeTerm S) : HuffmanCode.CodeTerm S :=
  .inl (.inr (.bin (Algebra.denote .identity : Behavior) t u))

private theorem valI_code : valI.code = Behavior.inr (Algebra.denote Term.identity) := by
  change Behavior.inr (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode ⟨0, by decide⟩) = _
  congr 1

private theorem valK_code : valK.code = Behavior.inr (Algebra.denote Term.k) := by
  change Behavior.inr (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode ⟨1, by decide⟩) = _
  congr 1
  apply Behavior.ext; intro x; apply Behavior.ext; intro y
  change ap (ap (Hstar.Oracle.PureNormal.denote (n := 0) Fin.elim0 (.lam (.lam (.head 1 .nil)))) x) y = _
  rw [Hstar.Oracle.PureNormal.denote_lam_apply, Hstar.Oracle.PureNormal.denote_lam_apply,
    Hstar.Oracle.PureNormal.denote_head, Behavior.k_apply]; rfl

private theorem valI_denote : valI.denote = Algebra.denote Term.identity := by
  have h := valI_code
  change Behavior.inr valI.denote = Behavior.inr (Algebra.denote Term.identity) at h
  have h1 := congrArg (fun z => ap (ap z ⊥) (Algebra.denote Term.identity)) h
  simpa [Behavior.inr_apply, Behavior.identity_apply] using h1

private theorem valK_denote : valK.denote = Algebra.denote Term.k := by
  have h := valK_code
  change Behavior.inr valK.denote = Behavior.inr (Algebra.denote Term.k) at h
  have h1 := congrArg (fun z => ap (ap z ⊥) (Algebra.denote Term.identity)) h
  simpa [Behavior.inr_apply, Behavior.identity_apply] using h1

private theorem valQApp_code (t u : HuffmanCode.CodeTerm S) :
    (valQApp t u).code = ap (ap QAPP t.code) u.code := by
  change Behavior.inl (Behavior.inr (Algebra.pair t.code u.code)) = _
  rw [show ap (ap QAPP t.code) u.code = Behavior.inl (Behavior.inr (Algebra.pair t.code u.code)) from by
    rw [QAPP, Behavior.comp_apply, Behavior.comp_apply]
    have h1 := Algebra.b_apply (D := Behavior) (Algebra.denote .inl)
      (ap (ap (Algebra.denote .b) (Algebra.denote .inr)) (ap (Algebra.denote .pair) t.code)) u.code
    have h2 := Algebra.b_apply (D := Behavior) (Algebra.denote .inr)
      (ap (Algebra.denote .pair) t.code) u.code
    exact h1.trans (congrArg Behavior.inl h2)]

private theorem valQApp_denote (t u : HuffmanCode.CodeTerm S) :
    (valQApp t u).denote = ap t.denote u.denote := by
  change ap (ap (Algebra.denote .identity) t.denote) u.denote = _
  rw [Behavior.identity_apply]

private theorem eval_val_eq (t : HuffmanCode.CodeTerm S) :
    app (embed EVAL) (embed t.code) = embed t.denote :=
  CompletedHuffmanGame.eval_val codeShapeL codeShapeR t

private theorem code_idem_pure (z : Behavior) : ap CODE (ap CODE z) = ap CODE z :=
  (HuffmanCode.data (root := S) trivial).isClosure.idempotent z

private theorem testcode_code_pure (z : Behavior) : ap TESTCODE (ap CODE z) = ap TESTCODE z := by
  rw [TESTCODE, HuffmanCode.TESTCODE, Behavior.comp_apply, Behavior.comp_apply, code_idem_pure]

private theorem testcode_bot_pure : ap TESTCODE ⊥ = ⊥ := by
  rw [TESTCODE, HuffmanCode.TESTCODE, codeShape, Behavior.comp_apply,
    HuffmanCode.code_bot_sum, HuffmanCode.test_bot]

private theorem testcode_top_pure : ap TESTCODE (Top.top : Behavior) = Top.top := by
  have htop : ap (HuffmanCode.CODE S) (Top.top : Behavior) = Top.top :=
    le_antisymm le_top ((HuffmanCode.data (root := S) trivial).isClosure.extensive _)
  rw [TESTCODE, HuffmanCode.TESTCODE, codeShape, Behavior.comp_apply, htop]
  exact HuffmanCode.test_top (root := S) trivial

private theorem code_idem (x : Completion) :
    app (embed CODE) (app (embed CODE) x) = app (embed CODE) x := by
  approximate_completion
  exact code_idem_pure _

private theorem testcode_code (x : Completion) :
    app (embed TESTCODE) (app (embed CODE) x) = app (embed TESTCODE) x := by
  approximate_completion
  exact testcode_code_pure _

private theorem canonical_code_of_valid {a : Completion} (hva : app (embed TESTCODE) a = I) :
    ∃ t : HuffmanCode.CodeTerm S, app (embed CODE) a = embed t.code :=
  CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR
    (code_idem a) (show app (embed TESTCODE) (app (embed CODE) a) = I by rw [testcode_code, hva])

/-! ## `SEMI`-typing, `CODE`-invariance, and `QLESS` sugar -/

theorem oless_semi (x y : Completion) :
    app SEMI (app (app OLESS x) y) = app (app OLESS x) y :=
  Hstar.Oracle.HybridQLess.oless_semi codeShapeL codeShapeR x y

theorem qless_semi (x y : Completion) :
    app SEMI (app (app QLESS x) y) = app (app QLESS x) y := by
  unfold QLESS
  generalize OLESS = o
  approximate_completion
  rw [qlessWrap_apply]
  exact (TestingLogic.rawSemi_fixed_iff _).mpr (TestingLogic.isSemi_rawSemi _)

theorem oless_code_invar (x y : Completion) :
    app (app OLESS (app (embed CODE) x)) (app (embed CODE) y) = app (app OLESS x) y :=
  Hstar.Oracle.HybridQLess.oless_code_invar codeShapeL codeShapeR x y

theorem qless_code_invar (x y : Completion) :
    app (app QLESS (app (embed CODE) x)) (app (embed CODE) y) = app (app QLESS x) y := by
  unfold QLESS
  generalize OLESS = o
  approximate_completion
  rw [qlessWrap_apply, qlessWrap_apply, code_idem_pure, code_idem_pure,
    testcode_code_pure, testcode_code_pure]

private theorem shape_qapp_ge (x y : Behavior) :
    ap (ap QAPP (ap (HuffmanCode.shape S) x)) (ap (HuffmanCode.shape S) y) ≤
      ap (HuffmanCode.shape S) (ap (ap QAPP x) y) := by
  have hq : ∀ u v : Behavior, ap (ap QAPP u) v = Behavior.inl (Behavior.inr (Algebra.pair u v)) := by
    intro u v
    have h := CompletedHybridCodes.qapp_apply (embed u) (embed v)
    simp only [Completion.app_embed] at h
    exact (Completion.embed_le_iff _ _).mp h.le |>.antisymm ((Completion.embed_le_iff _ _).mp h.ge)
  rw [hq, hq]
  set c := ap (HuffmanCode.shape S) (Behavior.inl (Behavior.inr (Algebra.pair x y)))
  have hle : Behavior.inl (Behavior.inr (Algebra.pair x y)) ≤ c :=
    (HuffmanCode.shape_closure S).extensive _
  have hfix : ap (HuffmanCode.shape S) c = c := (HuffmanCode.shape_closure S).idempotent _
  have hfix1 : ap (Hstar.TestingLogic.Testable.sumType (ap (HuffmanCode.layerOf codeShapeL) (HuffmanCode.shape S))
      (ap (HuffmanCode.layerOf codeShapeR) (HuffmanCode.shape S))) c = c := by
    rwa [HuffmanCode.shape_unfold S, HuffmanCode.layerOf_sum] at hfix
  rcases (Hstar.TestingLogic.Testable.sumType_fixed_iff (HuffmanCode.layerOf_isClosure _ _)
      (HuffmanCode.layerOf_isClosure _ _)).mp hfix1 with hc | hc | ⟨c1, hc, hc1⟩ | ⟨c1, hc, _⟩
  · rw [hc]; exact le_top
  · rw [hc] at hle
    have htop := Behavior.app_mono (Behavior.app_mono hle
      (le_refl (ap (Algebra.denote Term.k) (Top.top : Behavior)))) (le_refl ⊥)
    simp only [Behavior.inl_apply, Behavior.bot_apply, Behavior.k_apply] at htop
    exact (not_le_of_gt bot_lt_top htop).elim
  · rw [hc] at hle ⊢
    have hle1 : Behavior.inr (Algebra.pair x y) ≤ c1 := by
      have := Behavior.app_mono (Behavior.app_mono hle (le_refl (Algebra.denote Term.identity))) (le_refl ⊥)
      simpa only [Behavior.inl_apply, Behavior.identity_apply] using this
    rw [codeShapeL, HuffmanCode.layerOf_sum] at hc1
    rcases (Hstar.TestingLogic.Testable.sumType_fixed_iff (HuffmanCode.layerOf_isClosure _ _)
        (HuffmanCode.layerOf_isClosure _ _)).mp hc1 with rfl | rfl | ⟨_, rfl, _⟩ | ⟨c2, rfl, hc2⟩
    · exact Behavior.app_mono le_rfl le_top
    · have htop := Behavior.app_mono (Behavior.app_mono hle1 (le_refl ⊥))
        (le_refl (ap (Algebra.denote Term.k) (Top.top : Behavior)))
      simp only [Behavior.inr_apply, Behavior.bot_apply, Behavior.k_apply] at htop
      exact (not_le_of_gt bot_lt_top htop).elim
    · have htop := Behavior.app_mono (Behavior.app_mono hle1 (le_refl ⊥))
        (le_refl (ap (Algebra.denote Term.k) (Top.top : Behavior)))
      simp only [Behavior.inr_apply, Behavior.inl_apply, Behavior.bot_apply, Behavior.k_apply] at htop
      exact (not_le_of_gt bot_lt_top htop).elim
    · have hle2 : Algebra.pair x y ≤ c2 := by
        have := Behavior.app_mono (Behavior.app_mono hle1 (le_refl ⊥)) (le_refl (Algebra.denote Term.identity))
        simpa only [Behavior.inr_apply, Behavior.identity_apply] using this
      rw [HuffmanCode.layerOf_bin] at hc2
      rcases (Hstar.TestingLogic.Testable.prodType_fixed_iff (HuffmanCode.shape_closure S)
          (HuffmanCode.shape_closure S)).mp hc2 with rfl | ⟨x', y', rfl, hx', hy'⟩
      · exact Behavior.app_mono le_rfl (Behavior.app_mono le_rfl le_top)
      · have hx : x ≤ x' := by
          have := Behavior.app_mono hle2 (le_refl (Algebra.denote Term.k))
          rwa [Behavior.pair_k_apply, Behavior.pair_k_apply] at this
        have hy : y ≤ y' := by
          have := Behavior.app_mono hle2 (le_refl Behavior.falseSelector)
          rwa [Behavior.pair_false_apply, Behavior.pair_false_apply] at this
        have hsx : ap (HuffmanCode.shape S) x ≤ x' := by
          calc ap (HuffmanCode.shape S) x ≤ ap (HuffmanCode.shape S) x' :=
                Behavior.app_mono le_rfl hx
            _ = x' := hx'
        have hsy : ap (HuffmanCode.shape S) y ≤ y' := by
          calc ap (HuffmanCode.shape S) y ≤ ap (HuffmanCode.shape S) y' :=
                Behavior.app_mono le_rfl hy
            _ = y' := hy'
        exact Behavior.app_mono le_rfl (Behavior.app_mono le_rfl
          (Behavior.app_mono (Behavior.app_mono le_rfl hsx) hsy))
  · rw [hc] at hle
    have htop := Behavior.app_mono (Behavior.app_mono hle
      (le_refl (ap (Algebra.denote Term.k) (Top.top : Behavior)))) (le_refl ⊥)
    simp only [Behavior.inl_apply, Behavior.inr_apply, Behavior.bot_apply, Behavior.k_apply] at htop
    exact (not_le_of_gt bot_lt_top htop).elim

private theorem code_qapp_inr_k {b : Completion} (hvb : app (embed TESTCODE) b = I) :
    app (embed CODE) (app (app (embed QAPP) (app INR K)) b) =
      app (app (embed QAPP) (app INR K)) (app (embed CODE) b) := by
  obtain ⟨tb, htb⟩ := canonical_code_of_valid hvb
  have hkm : app (app (embed QAPP) (app INR K)) (embed tb.code) =
      embed (valQApp valK tb).code := by
    rw [Completion.app_embed, Completion.app_embed, Completion.app_embed, valQApp_code, valK_code]
    rfl
  have hle : app (embed CODE) (app (app (embed QAPP) (app INR K)) b) ≤
      app (app (embed QAPP) (app INR K)) (app (embed CODE) b) := by
    have h1 : b ≤ app (embed CODE) b := by
      approximate_completion
      exact (HuffmanCode.data (root := S) trivial).isClosure.extensive _
    have h2 : app (embed CODE) (app (app (embed QAPP) (app INR K)) (app (embed CODE) b)) =
        app (app (embed QAPP) (app INR K)) (app (embed CODE) b) := by
      rw [htb, hkm, Completion.app_embed]
      exact congrArg embed (CompletedHuffmanGame.cast_code codeShapeL codeShapeR (valQApp valK tb))
    calc app (embed CODE) (app (app (embed QAPP) (app INR K)) b)
        ≤ app (embed CODE) (app (app (embed QAPP) (app INR K)) (app (embed CODE) b)) :=
          Completion.app_mono le_rfl (Completion.app_mono le_rfl h1)
      _ = app (app (embed QAPP) (app INR K)) (app (embed CODE) b) := h2
  have hcode_eq : embed CODE = app (embed (Algebra.denote Term.closure))
      (embed (HuffmanCode.shape S) ⊔ embed (HuffmanCode.reject S)) := by
    rw [← Completion.embed_sup, Completion.app_embed]
    rfl
  have hshape_le_code : ∀ z : Completion, app (embed (HuffmanCode.shape S)) z ≤ app (embed CODE) z := by
    intro z
    rw [hcode_eq]
    calc app (embed (HuffmanCode.shape S)) z
        ≤ app (embed (HuffmanCode.shape S) ⊔ embed (HuffmanCode.reject S)) z :=
          Completion.app_mono le_sup_left le_rfl
      _ ≤ app (embed (HuffmanCode.shape S) ⊔ embed (HuffmanCode.reject S))
            (app (app (embed (Algebra.denote Term.closure))
              (embed (HuffmanCode.shape S) ⊔ embed (HuffmanCode.reject S))) z) :=
          Completion.app_mono le_rfl (Completion.le_closure _ _)
      _ ≤ app (app (embed (Algebra.denote Term.closure))
            (embed (HuffmanCode.shape S) ⊔ embed (HuffmanCode.reject S))) z :=
          Completion.map_closure_le _ _
  have hshape_eq : app (embed (HuffmanCode.shape S)) b = app (embed CODE) b := by
    have h1 : app (embed (HuffmanCode.shape S)) b ≤ app (embed CODE) b := hshape_le_code b
    have h2 : app (embed CODE) b ≤ app (embed (HuffmanCode.shape S)) b := by
      have htest_le : app (embed (HuffmanCode.test S)) (app (embed (HuffmanCode.shape S)) b) ≤ I := by
        calc app (embed (HuffmanCode.test S)) (app (embed (HuffmanCode.shape S)) b)
            ≤ app (embed (HuffmanCode.test S)) (app (embed CODE) b) :=
              Completion.app_mono le_rfl h1
          _ = app (embed TESTCODE) b := by
              approximate_completion
              rw [TESTCODE, HuffmanCode.TESTCODE, codeShape, Behavior.comp_apply]
              rfl
          _ = I := hvb
      have hfix_code : app (embed CODE) (app (embed (HuffmanCode.shape S)) b) =
          app (embed (HuffmanCode.shape S)) b := by
        have hbot : app (app (embed (HuffmanCode.test S)) (app (embed (HuffmanCode.shape S)) b)) BOT ≤
            app (embed (HuffmanCode.shape S)) b := by
          calc app (app (embed (HuffmanCode.test S)) (app (embed (HuffmanCode.shape S)) b)) BOT
              ≤ app I BOT := Completion.app_mono htest_le le_rfl
            _ = BOT := by approximate_completion; exact Behavior.identity_apply _
            _ ≤ app (embed (HuffmanCode.shape S)) b := Completion.embed_bot_le _
        have hrej : app (embed (HuffmanCode.reject S)) (app (embed (HuffmanCode.shape S)) b) ≤
            app (embed (HuffmanCode.shape S)) b := by
          have : app (embed (HuffmanCode.reject S)) (app (embed (HuffmanCode.shape S)) b) =
              app (app (embed (HuffmanCode.test S)) (app (embed (HuffmanCode.shape S)) b)) BOT := by
            approximate_completion
            unfold HuffmanCode.reject
            beta
          rwa [this]
        have hsh_idem : app (embed (HuffmanCode.shape S)) (app (embed (HuffmanCode.shape S)) b) =
            app (embed (HuffmanCode.shape S)) b := by
          approximate_completion
          exact (HuffmanCode.shape_closure S).idempotent _
        rw [hcode_eq]
        exact Completion.closure_fixed (by
          have hsup : app (embed (HuffmanCode.shape S) ⊔ embed (HuffmanCode.reject S))
              (app (embed (HuffmanCode.shape S)) b) =
              app (embed (HuffmanCode.shape S)) (app (embed (HuffmanCode.shape S)) b) ⊔
              app (embed (HuffmanCode.reject S)) (app (embed (HuffmanCode.shape S)) b) := by
            approximate_completion
            exact Behavior.sup_app _ _ _
          rw [hsup]
          exact sup_le hsh_idem.le hrej)
      calc app (embed CODE) b
          ≤ app (embed CODE) (app (embed (HuffmanCode.shape S)) b) :=
            Completion.app_mono le_rfl (by approximate_completion; exact (HuffmanCode.shape_closure S).extensive _)
        _ = app (embed (HuffmanCode.shape S)) b := hfix_code
    exact le_antisymm h1 h2
  have hge : app (app (embed QAPP) (app INR K)) (app (embed CODE) b) ≤
      app (embed CODE) (app (app (embed QAPP) (app INR K)) b) := by
    have hk_shape : app (embed (HuffmanCode.shape S)) (app INR K) = app INR K := by
      have hk_code : app (embed CODE) (app INR K) = app INR K := by
        have hkv : app INR K = embed valK.code := by
          rw [Completion.app_embed]
          exact congrArg embed valK_code.symm
        rw [hkv, Completion.app_embed]
        exact congrArg embed (CompletedHuffmanGame.cast_code codeShapeL codeShapeR valK)
      have h1 : app (embed (HuffmanCode.shape S)) (app INR K) ≤ app INR K :=
        (hshape_le_code _).trans hk_code.le
      exact le_antisymm h1 (by approximate_completion; exact (HuffmanCode.shape_closure S).extensive _)
    calc app (app (embed QAPP) (app INR K)) (app (embed CODE) b)
        = app (app (embed QAPP) (app (embed (HuffmanCode.shape S)) (app INR K)))
            (app (embed (HuffmanCode.shape S)) b) := by rw [hk_shape, hshape_eq]
      _ ≤ app (embed (HuffmanCode.shape S)) (app (app (embed QAPP) (app INR K)) b) := by
            approximate_completion
            exact shape_qapp_ge _ _
      _ ≤ app (embed CODE) (app (app (embed QAPP) (app INR K)) b) :=
            hshape_le_code _
  exact le_antisymm hle hge

theorem qless_eq_oless {a b : Completion}
    (hva : app (embed TESTCODE) a = I) (hvb : app (embed TESTCODE) b = I) :
    app (app QLESS a) b =
      app (app OLESS a) (app (app (embed QAPP) (app INR K)) b) := by
  obtain ⟨ta, hta_eq⟩ := canonical_code_of_valid hva
  obtain ⟨tb, htb_eq⟩ := canonical_code_of_valid hvb
  rw [← qless_code_invar a b, ← oless_code_invar a _, code_qapp_inr_k hvb, hta_eq, htb_eq]
  have h1 : app (app QLESS (embed ta.code)) (embed tb.code) =
      app SEMI (app (app OLESS (embed ta.code))
        (app (app (embed QAPP) (app INR K)) (embed tb.code))) := by
    unfold QLESS
    generalize OLESS = o
    approximate_completion
    rw [qlessWrap_apply]
    have hta : ap TESTCODE ta.code = Algebra.denote Term.identity :=
      CompletedHuffmanGame.testcode_val_pure codeShapeL codeShapeR ta
    have htb : ap TESTCODE tb.code = Algebra.denote Term.identity :=
      CompletedHuffmanGame.testcode_val_pure codeShapeL codeShapeR tb
    have hca' : ap CODE ta.code = ta.code :=
      CompletedHuffmanGame.cast_code codeShapeL codeShapeR ta
    have hcb' : ap CODE tb.code = tb.code :=
      CompletedHuffmanGame.cast_code codeShapeL codeShapeR tb
    rw [hta, htb, hca', hcb', Behavior.identity_apply, Behavior.identity_apply]
    rfl
  rw [h1]
  exact oless_semi _ _

/-! ## Strictness (`BOT`, `TOP`, and `CODE = TOP` clashes) -/

theorem oless_bot_left : app OLESS BOT = BOT :=
  Hstar.Oracle.HybridQLess.oless_bot_left codeShapeL codeShapeR

theorem oless_top_left : app OLESS TOP = TOP :=
  Hstar.Oracle.HybridQLess.oless_top_left codeShapeL codeShapeR

theorem qless_bot_left : app QLESS BOT = BOT := by
  unfold QLESS
  generalize OLESS = o
  approximate_completion
  apply Behavior.ext; intro y
  rw [qlessWrap_apply, testcode_bot_pure, Behavior.bot_apply,
    (TestingLogic.rawSemi_fixed_iff _).mpr (.inl rfl), Behavior.bot_apply]

theorem qless_top_left : app QLESS TOP = TOP := by
  unfold QLESS
  generalize OLESS = o
  approximate_completion
  apply Behavior.ext; intro y
  rw [qlessWrap_apply, testcode_top_pure, Behavior.top_apply,
    (TestingLogic.rawSemi_fixed_iff _).mpr (.inr (.inr rfl)), Behavior.top_apply]

theorem oless_bot_right {a : Completion} (hva : app (embed TESTCODE) a = I) :
    app (app OLESS a) BOT = BOT := by
  obtain ⟨t, ht⟩ := canonical_code_of_valid hva
  rw [← oless_code_invar a BOT, ht]
  have hcb : app (embed CODE) BOT = BOT := by
    rw [Completion.app_embed]
    exact congrArg embed (HuffmanCode.code_bot_sum codeShapeL codeShapeR)
  rw [hcb]
  exact Hstar.Oracle.HybridQLess.oless_bot_right codeShapeL codeShapeR t

theorem oless_top_right {a : Completion} (hva : app (embed TESTCODE) a = I) :
    app (app OLESS a) TOP = TOP := by
  obtain ⟨t, ht⟩ := canonical_code_of_valid hva
  rw [← oless_code_invar a TOP, ht]
  have htop : app (embed CODE) TOP = TOP := by
    rw [Completion.app_embed]
    exact congrArg embed
      (le_antisymm le_top ((HuffmanCode.data (root := S) trivial).isClosure.extensive _))
  rw [htop]
  exact Hstar.Oracle.HybridQLess.oless_top_right codeShapeL codeShapeR t

theorem qless_bot_right {a : Completion} (hva : app (embed TESTCODE) a = I) :
    app (app QLESS a) BOT = BOT := by
  obtain ⟨t, ht⟩ := canonical_code_of_valid hva
  rw [← qless_code_invar a BOT, ht]
  have hcb : app (embed CODE) BOT = BOT := by
    rw [Completion.app_embed]
    exact congrArg embed (HuffmanCode.code_bot_sum codeShapeL codeShapeR)
  rw [hcb]
  unfold QLESS
  generalize OLESS = o
  approximate_completion
  rw [qlessWrap_apply]
  have htv : ap TESTCODE t.code = Algebra.denote Term.identity :=
    CompletedHuffmanGame.testcode_val_pure codeShapeL codeShapeR t
  rw [htv, Behavior.identity_apply, testcode_bot_pure, Behavior.bot_apply,
    (TestingLogic.rawSemi_fixed_iff _).mpr (.inl rfl)]

theorem qless_top_right {a : Completion} (hva : app (embed TESTCODE) a = I) :
    app (app QLESS a) TOP = TOP := by
  obtain ⟨t, ht⟩ := canonical_code_of_valid hva
  rw [← qless_code_invar a TOP, ht]
  have htop : app (embed CODE) TOP = TOP := by
    rw [Completion.app_embed]
    exact congrArg embed
      (le_antisymm le_top ((HuffmanCode.data (root := S) trivial).isClosure.extensive _))
  rw [htop]
  unfold QLESS
  generalize OLESS = o
  approximate_completion
  rw [qlessWrap_apply]
  have htv : ap TESTCODE t.code = Algebra.denote Term.identity :=
    CompletedHuffmanGame.testcode_val_pure codeShapeL codeShapeR t
  rw [htv, Behavior.identity_apply, testcode_top_pure, Behavior.top_apply,
    (TestingLogic.rawSemi_fixed_iff _).mpr (.inr (.inr rfl))]

theorem oless_code_top_left {x : Completion} (hx : app (embed CODE) x = TOP) :
    app OLESS x = TOP :=
  Hstar.Oracle.HybridQLess.oless_code_top_left codeShapeL codeShapeR hx

theorem oless_code_top_right {a y : Completion}
    (hva : app (embed TESTCODE) a = I) (hy : app (embed CODE) y = TOP) :
    app (app OLESS a) y = TOP := by
  rw [← oless_code_invar a y, hy]
  obtain ⟨t, ht⟩ := canonical_code_of_valid hva
  rw [ht]
  exact Hstar.Oracle.HybridQLess.oless_top_right codeShapeL codeShapeR t

theorem qless_code_top_left {x : Completion} (hx : app (embed CODE) x = TOP) :
    app QLESS x = TOP := by
  have hcode1 : ∀ z : Completion, app QLESS (app (embed CODE) z) = app QLESS z := by
    intro z
    unfold QLESS
    generalize OLESS = o
    approximate_completion
    apply Behavior.ext; intro y
    rw [qlessWrap_apply, qlessWrap_apply, code_idem_pure, testcode_code_pure]
  rw [← hcode1 x, hx]
  exact qless_top_left

theorem qless_code_top_right {a y : Completion}
    (hva : app (embed TESTCODE) a = I) (hy : app (embed CODE) y = TOP) :
    app (app QLESS a) y = TOP := by
  rw [← qless_code_invar a y, hy]
  exact qless_top_right (by rw [testcode_code, hva])

/-! ## Order reflection & bounds on canonical codes -/

theorem oless_eval_canonical {a m : Completion}
    (hca : app (embed CODE) a = a) (hva : app (embed TESTCODE) a = I)
    (hcm : app (embed CODE) m = m) (hvm : app (embed TESTCODE) m = I) :
    app (app OLESS a) m =
      QLess.verdict (app (embed EVAL) a ≤ app (app (embed EVAL) m) OLESS) := by
  obtain ⟨ta, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hca hva
  obtain ⟨tm, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcm hvm
  rw [eval_val_eq, eval_val_eq]
  exact Hstar.Oracle.HybridQLess.oless_eval codeShapeL codeShapeR ta tm

theorem oless_true {a m : Completion}
    (hca : app (embed CODE) a = a) (hva : app (embed TESTCODE) a = I)
    (hcm : app (embed CODE) m = m) (hvm : app (embed TESTCODE) m = I)
    (hle : app (embed EVAL) a ≤ app (app (embed EVAL) m) OLESS) :
    app (app OLESS a) m = I := by
  rw [oless_eval_canonical hca hva hcm hvm, QLess.verdict, ite_eq_left hle]

theorem oless_false {a m : Completion}
    (hca : app (embed CODE) a = a) (hva : app (embed TESTCODE) a = I)
    (hcm : app (embed CODE) m = m) (hvm : app (embed TESTCODE) m = I)
    (hnle : ¬ app (embed EVAL) a ≤ app (app (embed EVAL) m) OLESS) :
    app (app OLESS a) m = BOT := by
  rw [oless_eval_canonical hca hva hcm hvm, QLess.verdict, ite_eq_right hnle]

theorem oless_le_identity {a m : Completion}
    (hva : app (embed TESTCODE) a = I) (hvm : app (embed TESTCODE) m = I) :
    app (app OLESS a) m ≤ I := by
  obtain ⟨ta, hta⟩ := canonical_code_of_valid hva
  obtain ⟨tm, htm⟩ := canonical_code_of_valid hvm
  rw [← oless_code_invar a m, hta, htm]
  exact Hstar.Oracle.HybridQLess.oless_le_identity codeShapeL codeShapeR ta tm

theorem qless_eval_canonical {a b : Completion}
    (hca : app (embed CODE) a = a) (hva : app (embed TESTCODE) a = I)
    (hcb : app (embed CODE) b = b) (hvb : app (embed TESTCODE) b = I) :
    app (app QLESS a) b = QLess.verdict (app (embed EVAL) a ≤ app (embed EVAL) b) := by
  obtain ⟨ta, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hca hva
  obtain ⟨tb, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcb hvb
  rw [qless_eq_oless hva hvb]
  have hkm : app (app (embed QAPP) (app INR K)) (embed tb.code) =
      embed (valQApp valK tb).code := by
    rw [Completion.app_embed, Completion.app_embed, Completion.app_embed, valQApp_code, valK_code]
    rfl
  rw [hkm, Hstar.Oracle.HybridQLess.oless_eval codeShapeL codeShapeR ta (valQApp valK tb),
    eval_val_eq, eval_val_eq, valQApp_denote, valK_denote]
  have hk : app (embed (ap (Algebra.denote Term.k) tb.denote)) OLESS = embed tb.denote := by
    generalize OLESS = o
    approximate_completion
    exact Behavior.k_apply tb.denote _
  rw [hk]

theorem qless_true {a b : Completion}
    (hca : app (embed CODE) a = a) (hva : app (embed TESTCODE) a = I)
    (hcb : app (embed CODE) b = b) (hvb : app (embed TESTCODE) b = I)
    (hle : app (embed EVAL) a ≤ app (embed EVAL) b) :
    app (app QLESS a) b = I := by
  rw [qless_eval_canonical hca hva hcb hvb, QLess.verdict, ite_eq_left hle]

theorem qless_false {a b : Completion}
    (hca : app (embed CODE) a = a) (hva : app (embed TESTCODE) a = I)
    (hcb : app (embed CODE) b = b) (hvb : app (embed TESTCODE) b = I)
    (hnle : ¬ app (embed EVAL) a ≤ app (embed EVAL) b) :
    app (app QLESS a) b = BOT := by
  rw [qless_eval_canonical hca hva hcb hvb, QLess.verdict, ite_eq_right hnle]

theorem qless_le_identity {a b : Completion}
    (hva : app (embed TESTCODE) a = I) (hvb : app (embed TESTCODE) b = I) :
    app (app QLESS a) b ≤ I := by
  rw [← qless_code_invar a b,
    qless_eval_canonical (code_idem a) (by rw [testcode_code, hva])
      (code_idem b) (by rw [testcode_code, hvb]), QLess.verdict]
  split_ifs
  · exact le_rfl
  · exact Completion.embed_bot_le _

theorem qless_refl {a : Completion} (hva : app (embed TESTCODE) a = I) :
    app (app QLESS a) a = I := by
  rw [← qless_code_invar a a]
  exact qless_true (code_idem a) (by rw [testcode_code, hva])
    (code_idem a) (by rw [testcode_code, hva]) le_rfl

theorem qless_qbot_left {b : Completion} (hvb : app (embed TESTCODE) b = I) :
    app (app QLESS (embed QBOT)) b = I := by
  rw [← qless_code_invar (embed QBOT) b, code_qbot]
  refine qless_true code_qbot testcode_qbot (code_idem b) (by rw [testcode_code, hvb]) ?_
  rw [eval_qbot]
  exact Completion.embed_bot_le _

theorem qless_qtop_right {a : Completion} (hva : app (embed TESTCODE) a = I) :
    app (app QLESS a) (embed QTOP) = I := by
  rw [← qless_code_invar a (embed QTOP), code_qtop]
  obtain ⟨ta, hta⟩ := canonical_code_of_valid hva
  rw [hta]
  refine qless_true (by rw [Completion.app_embed]; exact congrArg embed (CompletedHuffmanGame.cast_code codeShapeL codeShapeR ta))
    (by rw [Completion.app_embed]; exact congrArg embed (CompletedHuffmanGame.testcode_val_pure codeShapeL codeShapeR ta))
    code_qtop testcode_qtop ?_
  rw [eval_qtop, eval_val_eq]
  exact (Completion.embed_le_iff _ _).mpr le_top

theorem oless_qbot_left {m : Completion} (hvm : app (embed TESTCODE) m = I) :
    app (app OLESS (embed QBOT)) m = I := by
  rw [← oless_code_invar (embed QBOT) m, code_qbot]
  refine oless_true code_qbot testcode_qbot (code_idem m) (by rw [testcode_code, hvm]) ?_
  rw [eval_qbot]
  exact Completion.embed_bot_le _

/-- Answer re-checking contraction: for any canonical code `m` denoting a `SEMI`
verdict `≤ I`, `QLESS (INR I) m = EVAL m`. -/
theorem qless_recheck {m : Completion}
    (hcm : app (embed CODE) m = m) (hvm : app (embed TESTCODE) m = I)
    (hsemi : app SEMI (app (embed EVAL) m) = app (embed EVAL) m)
    (hle : app (embed EVAL) m ≤ I) :
    app (app QLESS (app INR I)) m = app (embed EVAL) m := by
  have hi_lit : IsLiteral I := ⟨⟨0, by decide⟩, by
    have h := valI_denote
    change I = embed (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode ⟨0, by decide⟩)
    exact (congrArg embed h).symm⟩
  rw [qless_eval_canonical (code_inr_literal hi_lit) (testcode_inr_literal hi_lit) hcm hvm,
    CompletedHybridCodes.eval_inr_literal]
  obtain ⟨tm, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hcm hvm
  rw [eval_val_eq] at hsemi hle ⊢
  rw [Completion.app_embed] at hsemi
  have hsemi' : ap rawSemi tm.denote = tm.denote :=
    le_antisymm ((Completion.embed_le_iff _ _).mp hsemi.le)
      ((Completion.embed_le_iff _ _).mp hsemi.ge)
  have hsm := (TestingLogic.rawSemi_fixed_iff tm.denote).mp hsemi'
  rcases hsm with hbot | hid | htop
  · rw [hbot, QLess.verdict, ite_eq_right]
    intro h
    exact Plotkin.idB_ne_bot (le_bot_iff.mp ((Completion.embed_le_iff _ _).mp h))
  · rw [hid, QLess.verdict, ite_eq_left le_rfl]
  · rw [htop] at hle
    exact (TestingLogic.Verdict.identity_ne_top
      (le_antisymm le_top ((Completion.embed_le_iff _ _).mp hle))).elim

private theorem testcode_semi_top_eq_div (x : Behavior) :
    ap rawSemi (ap (ap TESTCODE x) Top.top) = ap Behavior.div (ap TESTCODE x) := by
  have hsemi : TestingLogic.IsSemi (ap TESTCODE x) := by
    rw [TESTCODE, HuffmanCode.TESTCODE, Behavior.comp_apply]
    exact (HuffmanCode.isTest S).isSemi _
  rcases hsemi with hbot | hid | htop
  · rw [hbot, Behavior.bot_apply, Behavior.div_bot]
    exact (TestingLogic.rawSemi_fixed_iff ⊥).mpr (.inl rfl)
  · have hdiv_id : ap Behavior.div (Algebra.denote .identity) = Top.top := by
      rcases Behavior.div_range (Algebra.denote .identity) with h | h
      · have hle : Algebra.denote .identity ≤ ap Behavior.div (Algebra.denote .identity) :=
          (Behavior.app_mono Behavior.div_is_closure.1 (le_refl _)).trans_eq'
            (Behavior.identity_apply _)
        exact (Plotkin.idB_ne_bot (le_bot_iff.mp (hle.trans_eq h))).elim
      · exact h
    rw [hid, Behavior.identity_apply, hdiv_id]
    exact (TestingLogic.rawSemi_fixed_iff Top.top).mpr (.inr (.inr rfl))
  · rw [htop, Behavior.top_apply, Behavior.div_top]
    exact (TestingLogic.rawSemi_fixed_iff Top.top).mpr (.inr (.inr rfl))

theorem tran_oless_top :
    app (app (embed (Algebra.denote .c)) OLESS) TOP =
      Completion.comp (embed Behavior.div) (embed TESTCODE) := by
  unfold OLESS Hstar.Oracle.HybridQLess.OLESS
  generalize Semiset.sem .oracle = o
  approximate_completion
  rename_i i
  apply Behavior.ext; intro x
  have htr : ap (ap (ap (Algebra.denote .c)
      (ap (Hstar.Oracle.HybridQLess.olessWrap S) (i o).val)) Top.top) x =
      ap (ap (ap (Hstar.Oracle.HybridQLess.olessWrap S) (i o).val) x) Top.top :=
    Algebra.c_apply (D := Behavior) _ _ _
  rw [htr, Behavior.comp_apply, Hstar.Oracle.HybridQLess.olessWrap_apply]
  change ap rawSemi (ap (ap TESTCODE x) (ap (ap TESTCODE Top.top) _)) = _
  rw [testcode_top_pure, Behavior.top_apply]
  exact testcode_semi_top_eq_div x

theorem tran_qless_top :
    app (app (embed (Algebra.denote .c)) QLESS) TOP =
      Completion.comp (embed Behavior.div) (embed TESTCODE) := by
  unfold QLESS
  generalize OLESS = o
  approximate_completion
  rename_i i
  apply Behavior.ext; intro x
  have htr : ap (ap (ap (Algebra.denote .c) (ap qlessWrap (i o).val)) Top.top) x =
      ap (ap (ap qlessWrap (i o).val) x) Top.top :=
    Algebra.c_apply (D := Behavior) _ _ _
  rw [htr, Behavior.comp_apply, qlessWrap_apply, testcode_top_pure, Behavior.top_apply]
  exact testcode_semi_top_eq_div x

private theorem eq_testcode_of_pure {f : Completion}
    (h : ∀ b : Behavior, app f (embed b) = embed (ap TESTCODE b)) :
    f = embed TESTCODE := by
  apply Completion.ext_app; intro x
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun b => ?_
    calc embed (ap a.val b.val) ≤ app f (embed b.val) := Completion.embed_app_le a.property le_rfl
      _ = embed (ap TESTCODE b.val) := h b.val
      _ ≤ app (embed TESTCODE) x := Completion.embed_app_le le_rfl b.property
  · refine iSup_le fun a => iSup_le fun b => ?_
    have hle : ap a.val b.val ≤ ap TESTCODE b.val :=
      Behavior.app_mono ((Completion.embed_le_iff _ _).mp a.property) le_rfl
    calc embed (ap a.val b.val) ≤ embed (ap TESTCODE b.val) := (Completion.embed_le_iff _ _).mpr hle
      _ = app f (embed b.val) := (h b.val).symm
      _ ≤ app f x := Completion.app_mono le_rfl b.property

private theorem testcode_semi_cases (b : Behavior) :
    ap TESTCODE b = ⊥ ∨ ap TESTCODE b = Algebra.denote .identity ∨ ap TESTCODE b = Top.top := by
  rw [TESTCODE, HuffmanCode.TESTCODE, Behavior.comp_apply]
  exact (HuffmanCode.isTest S).isSemi _

private theorem qless_bot_of_testcode_bot {b : Behavior} (hb : ap TESTCODE b = ⊥) (y : Completion) :
    app (app QLESS (embed b)) y = BOT := by
  unfold QLESS
  generalize OLESS = o
  approximate_completion
  rw [qlessWrap_apply, hb, Behavior.bot_apply]
  exact (TestingLogic.rawSemi_fixed_iff ⊥).mpr (.inl rfl)

private theorem qless_top_of_testcode_top {b : Behavior} (hb : ap TESTCODE b = Top.top) (y : Completion) :
    app (app QLESS (embed b)) y = TOP := by
  unfold QLESS
  generalize OLESS = o
  approximate_completion
  rw [qlessWrap_apply, hb, Behavior.top_apply]
  exact (TestingLogic.rawSemi_fixed_iff Top.top).mpr (.inr (.inr rfl))

theorem copy_qless : app (embed (Algebra.denote .w)) QLESS = embed TESTCODE := by
  apply eq_testcode_of_pure; intro b
  have hw : app (app (embed (Algebra.denote .w)) QLESS) (embed b) = app (app QLESS (embed b)) (embed b) := by
    generalize QLESS = q
    approximate_completion
    exact Algebra.w_apply (D := Behavior) _ _
  rw [hw]
  rcases testcode_semi_cases b with h | h | h
  · rw [h, qless_bot_of_testcode_bot h]
  · rw [h]
    exact qless_refl (by rw [Completion.app_embed, h])
  · rw [h, qless_top_of_testcode_top h]

theorem qless_qbot : app QLESS (embed QBOT) = embed TESTCODE := by
  apply eq_testcode_of_pure; intro b
  have hqb : ap TESTCODE QBOT = Algebra.denote .identity := by
    have h := testcode_qbot; rw [Completion.app_embed] at h; exact Completion.embedding.injective h
  rcases testcode_semi_cases b with h | h | h
  · rw [h]
    unfold QLESS; generalize OLESS = o
    approximate_completion
    rw [qlessWrap_apply, hqb, h, Behavior.bot_apply, Behavior.identity_apply]
    exact (TestingLogic.rawSemi_fixed_iff ⊥).mpr (.inl rfl)
  · rw [h]
    exact qless_qbot_left (by rw [Completion.app_embed, h])
  · rw [h]
    unfold QLESS; generalize OLESS = o
    approximate_completion
    rw [qlessWrap_apply, hqb, h, Behavior.top_apply, Behavior.identity_apply]
    exact (TestingLogic.rawSemi_fixed_iff Top.top).mpr (.inr (.inr rfl))

theorem tran_qless_qtop :
    app (app (embed (Algebra.denote .c)) QLESS) (embed QTOP) = embed TESTCODE := by
  apply eq_testcode_of_pure; intro b
  have htr : app (app (app (embed (Algebra.denote .c)) QLESS) (embed QTOP)) (embed b) =
      app (app QLESS (embed b)) (embed QTOP) := by
    generalize QLESS = q
    approximate_completion
    exact Algebra.c_apply (D := Behavior) _ _ _
  rw [htr]
  rcases testcode_semi_cases b with h | h | h
  · rw [h, qless_bot_of_testcode_bot h]
  · rw [h]
    exact qless_qtop_right (by rw [Completion.app_embed, h])
  · rw [h, qless_top_of_testcode_top h]

theorem oless_qbot : app OLESS (embed QBOT) = embed TESTCODE := by
  apply eq_testcode_of_pure; intro b
  have hqb : ap TESTCODE QBOT = Algebra.denote .identity := by
    have h := testcode_qbot; rw [Completion.app_embed] at h; exact Completion.embedding.injective h
  rcases testcode_semi_cases b with h | h | h
  · rw [h]
    unfold OLESS Hstar.Oracle.HybridQLess.OLESS; generalize Semiset.sem .oracle = o
    approximate_completion
    rw [Hstar.Oracle.HybridQLess.olessWrap_apply]
    change ap rawSemi (ap (ap TESTCODE QBOT) (ap (ap TESTCODE b) _)) = ⊥
    rw [hqb, h, Behavior.bot_apply, Behavior.identity_apply]
    exact (TestingLogic.rawSemi_fixed_iff ⊥).mpr (.inl rfl)
  · rw [h]
    exact oless_qbot_left (by rw [Completion.app_embed, h])
  · rw [h]
    unfold OLESS Hstar.Oracle.HybridQLess.OLESS; generalize Semiset.sem .oracle = o
    approximate_completion
    rw [Hstar.Oracle.HybridQLess.olessWrap_apply]
    change ap rawSemi (ap (ap TESTCODE QBOT) (ap (ap TESTCODE b) _)) = Top.top
    rw [hqb, h, Behavior.top_apply, Behavior.identity_apply]
    exact (TestingLogic.rawSemi_fixed_iff Top.top).mpr (.inr (.inr rfl))

end Hstar.Pomagma.CompletedHybridOracle
