module

public import Hstar.Pomagma.CompletedHybridOracle
import Hstar.CombinatorEquations
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Pomagma.CompletedOrder

/-! # Completed extensional quoting comonad over hybrid structural codes

Builds five concrete combinators inside `Hstar.Observation.Completion`:
- `SAPP`: pure `SKJ` semiset-monadic lift of `QAPP`;
- `QEQ`: concrete `SKJO` semantic equality delta from `QLESS`;
- `CLOSEOF`: pure `SKJ` equivalence-class closure parameterized by an equality delta;
- `CLOSE`: concrete `SKJO` quoting comonad `CLOSEOF QEQ`;
- `CAPP`: concrete `SKJO` comonadic application `COMP (B CLOSE) SAPP`.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedQuotient

open Hstar Hstar.Observation Hstar.Observation.Behavior
open Hstar.ClosedLambda
open Hstar.Pomagma Hstar.Pomagma.CompletedHybridCodes Hstar.Pomagma.CompletedHybridOracle
open Completion (embed app comp)

local notation "ap" => Behavior.app
local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "W" => embed (Algebra.denote Term.w)
local notation "BOX" => embed (Algebra.denote Term.box)
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "SEMI" => embed Behavior.rawSemi

/-! ## Left-continuous `iSup` helper on `Completion` -/

private theorem b_apply (f g x : Completion) :
    app (app (app B f) g) x = app f (app g x) :=
  Completion.comp_apply f g x

private theorem app_embed_iSup_left {ι : Sort*} (x : ι → Completion) (b : Behavior) :
    app (⨆ i, x i) (embed b) = ⨆ i, app (x i) (embed b) := by
  refine le_antisymm ?_ (iSup_le fun i => Completion.app_mono (le_iSup x i) le_rfl)
  induction b using Quotient.inductionOn with | h c =>
  have cons (v : Completion) (ts : List Code) :
      c :: ts ∈ v.carrier ↔ ts ∈ (app v (embed (Behavior.ofCode c))).carrier := by
    rw [Completion.app_left, Completion.mem_iSup]
    constructor
    · intro ht
      obtain ⟨d, hd, hv⟩ := v.covered ht
      exact ⟨⟨d, hv⟩, (Behavior.mem_traces_app _ _ _).mpr hd⟩
    · rintro ⟨d, hd⟩
      exact d.property ((Behavior.mem_traces_app _ _ _).mp hd)
  intro ts hts
  change ts ∈ (app (⨆ i, x i) (embed (Behavior.ofCode c))).carrier at hts
  rw [← cons] at hts
  rw [Completion.mem_iSup] at hts ⊢
  rcases hts with ⟨i, hi⟩
  exact ⟨i, (cons (x i) ts).mp hi⟩

private theorem app_iSup_left {ι : Sort*} (x : ι → Completion) (y : Completion) :
    app (⨆ i, x i) y = ⨆ i, app (x i) y := by
  refine le_antisymm ?_ (iSup_le fun i => Completion.app_mono (le_iSup x i) le_rfl)
  have hright (u : Completion) : app u y = ⨆ b : Completion.Below y, app u (embed b.val) := by
    refine le_antisymm ?_ (iSup_le fun b => Completion.app_mono le_rfl b.property)
    refine iSup_le fun a => iSup_le fun b => le_iSup_of_le b ?_
    exact Completion.embed_app_le a.property le_rfl
  rw [hright]
  refine iSup_le fun b => ?_
  rw [app_embed_iSup_left]
  exact iSup_le fun i => le_iSup_of_le i (Completion.app_mono le_rfl b.property)

private theorem box_apply (x f : Completion) : app (app BOX x) f = app f x := by
  approximate_completion
  exact Behavior.box_apply _ _

private theorem isCode_val (t : HuffmanCode.CodeTerm codeShape) : IsCode (embed t.code) :=
  ⟨CompletedHuffmanGame.code_val codeShapeL codeShapeR t,
   CompletedHuffmanGame.testcode_val codeShapeL codeShapeR t⟩

/-! ## `SAPP`: semiset-monadic lift of `QAPP` -/

/-- Pure `SKJ` semiset-monadic lift of `QAPP`: `λ s t f. s (λ c. t (λ d. f (QAPP c d)))`. -/
def SAPP : Behavior :=
  lam3 (v2 ⋆ (cst (Algebra.denote .b) ⋆ v1 ⋆
    (cst (Algebra.denote .b) ⋆ (cst (Algebra.denote .b) ⋆ v0) ⋆ cst QAPP)))

private theorem sapp_pure (s t f : Behavior) :
    ap (ap (ap SAPP s) t) f =
      ap s (Algebra.comp t (Algebra.comp (ap (Algebra.denote .b) f) QAPP)) := by
  unfold SAPP; beta

theorem closed_sapp : Completed.Closed (embed SAPP) :=
  Completed.closed_embed SAPP

theorem sapp_apply (s t f : Completion) :
    app (app (app (embed SAPP) s) t) f =
      app s (comp t (comp (app B f) (embed QAPP))) := by
  approximate_completion
  exact sapp_pure _ _ _

theorem sapp_eq_combinators :
    embed SAPP =
      comp (app B (app (app C B) (comp (app (app C B) (embed QAPP)) B)))
        (comp (app (app C B) B) B) := by
  apply Completion.ext_app; intro s
  apply Completion.ext_app; intro t
  apply Completion.ext_app; intro f
  rw [sapp_apply, Completion.comp_apply, Completion.comp_apply, b_apply,
    Completion.tran_apply, Completion.tran_apply, b_apply, b_apply,
    Completion.comp_apply, Completion.tran_apply, b_apply]
  rfl

theorem sapp_bot : app (embed SAPP) BOT = BOT := by
  apply Completion.ext_app; intro t
  apply Completion.ext_app; intro f
  rw [sapp_apply, Completion.bot_apply, Completion.bot_apply, Completion.bot_apply]

theorem sapp_top : app (embed SAPP) TOP = TOP := by
  apply Completion.ext_app; intro t
  apply Completion.ext_app; intro f
  rw [sapp_apply, Completion.top_apply, Completion.top_apply, Completion.top_apply]

theorem sapp_sup_left (s1 s2 : Completion) :
    app (embed SAPP) (s1 ⊔ s2) = app (embed SAPP) s1 ⊔ app (embed SAPP) s2 := by
  apply Completion.ext_app; intro t
  apply Completion.ext_app; intro f
  rw [sapp_apply, Completion.sup_app, Completion.sup_app, Completion.sup_app,
    sapp_apply, sapp_apply]

theorem sapp_ci_left (c t : Completion) :
    app (app (embed SAPP) (app BOX c)) t =
      comp t (app (app C B) (app (embed QAPP) c)) := by
  apply Completion.ext_app; intro f
  rw [sapp_apply, box_apply, Completion.comp_apply, Completion.comp_apply,
    Completion.comp_apply, Completion.tran_apply]

theorem sapp_ci_ci (c d : Completion) :
    app (app (embed SAPP) (app BOX c)) (app BOX d) =
      app BOX (app (app (embed QAPP) c) d) := by
  apply Completion.ext_app; intro f
  rw [sapp_ci_left, Completion.comp_apply, box_apply, Completion.tran_apply,
    b_apply, box_apply]

private def valQApp (t u : HuffmanCode.CodeTerm codeShape) : HuffmanCode.CodeTerm codeShape :=
  .inl (.inr (.bin (Algebra.denote .identity : Behavior) t u))

private theorem valQApp_code (t u : HuffmanCode.CodeTerm codeShape) :
    embed (valQApp t u).code = app (app (embed QAPP) (embed t.code)) (embed u.code) := by
  rw [qapp_apply]
  simp only [Completion.app_embed]
  rfl

theorem sapp_enumcode_le :
    app (app (embed SAPP) (embed ENUMCODE)) (embed ENUMCODE) ≤ embed ENUMCODE := by
  apply Completion.le_of_app_le; intro f
  rw [sapp_apply]
  refine (enumcode_le_iff _ _).mpr fun t => ?_
  rw [Completion.comp_apply, Completion.comp_apply]
  refine (enumcode_le_iff _ _).mpr fun u => ?_
  rw [b_apply, ← valQApp_code t u]
  exact (enumcode_le_iff f _).mp le_rfl (valQApp t u)

/-! ## `QEQ`: concrete `SKJO` semantic equality delta -/

/-- Concrete `SKJO` semantic equality delta from `QLESS`:
`λ c d. QLESS c d (QLESS d c)`. -/
def QEQ : Completion :=
  app (app S (comp S QLESS)) (app C QLESS)

theorem qeq_def : QEQ = app (app S (comp S QLESS)) (app C QLESS) := rfl

theorem qeq_apply (c d : Completion) :
    app (app QEQ c) d = app (app (app QLESS c) d) (app (app QLESS d) c) := by
  rw [qeq_def, Completion.subs_apply, Completion.comp_apply, Completion.subs_apply,
    Completion.tran_apply]

theorem closed_qeq : Completed.Closed QEQ :=
  Completed.closed_app
    (Completed.closed_app (Completed.closed_embed _)
      (Completed.closed_app (Completed.closed_app (Completed.closed_embed _)
        (Completed.closed_embed _)) closed_qless))
    (Completed.closed_app (Completed.closed_embed _) closed_qless)

theorem qeq_bot : app QEQ BOT = BOT := by
  apply Completion.ext_app; intro d
  rw [qeq_apply, qless_bot_left, Completion.bot_apply, Completion.bot_apply]

theorem qeq_top : app QEQ TOP = TOP := by
  apply Completion.ext_app; intro d
  rw [qeq_apply, qless_top_left, Completion.top_apply, Completion.top_apply]

private theorem semi_app_semi (x y : Completion) :
    app SEMI (app (app SEMI x) (app SEMI y)) = app (app SEMI x) (app SEMI y) := by
  approximate_completion
  rename_i i
  rcases TestingLogic.isSemi_rawSemi (i x).val with hx | hx | hx <;>
    rcases TestingLogic.isSemi_rawSemi (i y).val with hy | hy | hy <;>
    rw [hx, hy]
  · rw [Behavior.bot_apply]; exact (TestingLogic.rawSemi_fixed_iff _).mpr (.inl rfl)
  · rw [Behavior.bot_apply]; exact (TestingLogic.rawSemi_fixed_iff _).mpr (.inl rfl)
  · rw [Behavior.bot_apply]; exact (TestingLogic.rawSemi_fixed_iff _).mpr (.inl rfl)
  · rw [Behavior.identity_apply]; exact (TestingLogic.rawSemi_fixed_iff _).mpr (.inl rfl)
  · rw [Behavior.identity_apply]; exact (TestingLogic.rawSemi_fixed_iff _).mpr (.inr (.inl rfl))
  · rw [Behavior.identity_apply]; exact (TestingLogic.rawSemi_fixed_iff _).mpr (.inr (.inr rfl))
  · rw [Behavior.top_apply]; exact (TestingLogic.rawSemi_fixed_iff _).mpr (.inr (.inr rfl))
  · rw [Behavior.top_apply]; exact (TestingLogic.rawSemi_fixed_iff _).mpr (.inr (.inr rfl))
  · rw [Behavior.top_apply]; exact (TestingLogic.rawSemi_fixed_iff _).mpr (.inr (.inr rfl))

private theorem semi_app_self (x : Completion) :
    app (app SEMI x) (app SEMI x) = app SEMI x := by
  approximate_completion
  rename_i i
  rcases TestingLogic.isSemi_rawSemi (i x).val with hx | hx | hx <;> rw [hx]
  · exact Behavior.bot_apply _
  · exact Behavior.identity_apply _
  · exact Behavior.top_apply _

theorem fixes_semi_qeq (c d : Completion) :
    app SEMI (app (app QEQ c) d) = app (app QEQ c) d := by
  rw [qeq_apply, ← qless_semi c d, ← qless_semi d c]
  exact semi_app_semi _ _

theorem qeq_code (c d : Completion) :
    app (app QEQ c) d = app (app QEQ (app (embed CODE) c)) (app (embed CODE) d) := by
  rw [qeq_apply, qeq_apply, qless_code_invar c d, qless_code_invar d c]

theorem w_qeq : app W QEQ = embed TESTCODE := by
  apply Completion.ext_app; intro x
  rw [Completion.copy_apply, qeq_apply]
  have hw : app (app QLESS x) x = app (embed TESTCODE) x := by
    rw [← Completion.copy_apply, copy_qless]
  rw [hw, ← semi_testcode x]
  exact semi_app_self _

theorem qeq_eq_id {a b : Completion} (ha : IsCode a) (hb : IsCode b)
    (h : app (embed EVAL) a = app (embed EVAL) b) :
    app (app QEQ a) b = I := by
  rw [qeq_apply, qless_true ha.1 ha.2 hb.1 hb.2 h.le, qless_true hb.1 hb.2 ha.1 ha.2 h.ge,
    Completion.identity_apply]

theorem qeq_eq_bot_of_not_le {a b : Completion} (ha : IsCode a) (hb : IsCode b)
    (h : ¬ app (embed EVAL) a ≤ app (embed EVAL) b) :
    app (app QEQ a) b = BOT := by
  rw [qeq_apply, qless_false ha.1 ha.2 hb.1 hb.2 h, Completion.bot_apply]

theorem qeq_eq_bot_of_not_ge {a b : Completion} (ha : IsCode a) (hb : IsCode b)
    (h : ¬ app (embed EVAL) b ≤ app (embed EVAL) a) :
    app (app QEQ a) b = BOT := by
  rw [qeq_apply, qless_false hb.1 hb.2 ha.1 ha.2 h]
  by_cases hab : app (embed EVAL) a ≤ app (embed EVAL) b
  · rw [qless_true ha.1 ha.2 hb.1 hb.2 hab, Completion.identity_apply]
  · rw [qless_false ha.1 ha.2 hb.1 hb.2 hab, Completion.bot_apply]

theorem qeq_symm {a b : Completion} (ha : IsCode a) (hb : IsCode b) :
    app (app QEQ a) b = app (app QEQ b) a := by
  by_cases hab : app (embed EVAL) a ≤ app (embed EVAL) b
  · by_cases hba : app (embed EVAL) b ≤ app (embed EVAL) a
    · have h := le_antisymm hab hba
      rw [qeq_eq_id ha hb h, qeq_eq_id hb ha h.symm]
    · rw [qeq_eq_bot_of_not_ge ha hb hba, qeq_eq_bot_of_not_le hb ha hba]
  · rw [qeq_eq_bot_of_not_le ha hb hab, qeq_eq_bot_of_not_ge hb ha hab]

theorem qeq_le_qless {a b : Completion} (ha : IsCode a) (hb : IsCode b) :
    app (app QEQ a) b ≤ app (app QLESS a) b := by
  by_cases hab : app (embed EVAL) a ≤ app (embed EVAL) b
  · rw [qless_true ha.1 ha.2 hb.1 hb.2 hab]
    by_cases hba : app (embed EVAL) b ≤ app (embed EVAL) a
    · rw [qeq_eq_id ha hb (le_antisymm hab hba)]
    · rw [qeq_eq_bot_of_not_ge ha hb hba]; exact Completion.embed_bot_le _
  · rw [qeq_eq_bot_of_not_le ha hb hab]; exact Completion.embed_bot_le _

/-! ## `CLOSEOF`: pure `SKJ` equivalence-class closure -/

def closeOfInner : Behavior :=
  lam3 (v2 ⋆ v0 ⋆ v1 ⋆ (cst (Algebra.denote .box) ⋆ v1))

def closeOfStep : Behavior :=
  lam3 (v1 ⋆ (cst closeOfInner ⋆ v2 ⋆ v0))

/-- Pure `SKJ` equivalence-class closure parameterized by an equality delta `eq`:
`λ eq s. s ⊔ ENUMCODE (λ d. s (λ c. eq c d (BOX d)))`. -/
def CLOSEOF : Behavior :=
  lam2 (cst (Algebra.denote .j) ⋆ v0 ⋆ (cst ENUMCODE ⋆ (cst closeOfStep ⋆ v1 ⋆ v0)))

private theorem closeOfInner_apply (eq d c : Completion) :
    app (app (app (embed closeOfInner) eq) d) c = app (app (app eq c) d) (app BOX d) := by
  approximate_completion
  unfold closeOfInner; beta

private theorem closeOfStep_apply (eq s d : Completion) :
    app (app (app (embed closeOfStep) eq) s) d =
      app s (app (app (embed closeOfInner) eq) d) := by
  approximate_completion
  unfold closeOfStep; beta

private theorem closeof_apply (eq s : Completion) :
    app (app (embed CLOSEOF) eq) s =
      s ⊔ app (embed ENUMCODE) (app (app (embed closeOfStep) eq) s) := by
  approximate_completion
  unfold CLOSEOF; beta

theorem closed_closeof : Completed.Closed (embed CLOSEOF) :=
  Completed.closed_embed CLOSEOF

theorem id_le_closeof (eq : Completion) : I ≤ app (embed CLOSEOF) eq := by
  apply Completion.le_of_app_le; intro s
  rw [Completion.identity_apply, closeof_apply]
  exact le_sup_left

theorem closeof_bot (eq : Completion) : app (app (embed CLOSEOF) eq) BOT = BOT := by
  rw [closeof_apply]
  refine le_antisymm (sup_le le_rfl ?_) (Completion.embed_bot_le _)
  refine (enumcode_le_iff _ BOT).mpr fun t => ?_
  rw [closeOfStep_apply, Completion.bot_apply]

theorem closeof_top (eq : Completion) : app (app (embed CLOSEOF) eq) TOP = TOP :=
  le_antisymm (Completion.le_embed_top _)
    (le_sup_left.trans_eq (closeof_apply eq TOP).symm)

theorem closeof_sup (eq s t : Completion) :
    app (app (embed CLOSEOF) eq) (s ⊔ t) =
      app (app (embed CLOSEOF) eq) s ⊔ app (app (embed CLOSEOF) eq) t := by
  have hstep : app (app (embed closeOfStep) eq) (s ⊔ t) =
      app (app (embed closeOfStep) eq) s ⊔ app (app (embed closeOfStep) eq) t := by
    apply Completion.ext_app; intro d
    rw [closeOfStep_apply, Completion.sup_app, Completion.sup_app,
      closeOfStep_apply, closeOfStep_apply]
  rw [closeof_apply, closeof_apply, closeof_apply, hstep, additive_enumcode, sup_sup_sup_comm]

theorem ci_le_closeof_of_eq {eq c d : Completion} (hd : IsCode d)
    (h : app (app eq c) d = I) :
    app BOX d ≤ app (app (embed CLOSEOF) eq) (app BOX c) := by
  obtain ⟨td, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hd.1 hd.2
  rw [closeof_apply]
  refine le_trans ?_ le_sup_right
  calc app BOX (embed td.code)
      = app I (app BOX (embed td.code)) := (Completion.identity_apply _).symm
    _ = app (app (app eq c) (embed td.code)) (app BOX (embed td.code)) := by rw [h]
    _ = app (app (app (embed closeOfInner) eq) (embed td.code)) c :=
          (closeOfInner_apply eq (embed td.code) c).symm
    _ = app (app BOX c) (app (app (embed closeOfInner) eq) (embed td.code)) :=
          (box_apply c _).symm
    _ = app (app (app (embed closeOfStep) eq) (app BOX c)) (embed td.code) :=
          (closeOfStep_apply eq (app BOX c) (embed td.code)).symm
    _ ≤ app (embed ENUMCODE) (app (app (embed closeOfStep) eq) (app BOX c)) :=
          (enumcode_le_iff _ _).mp le_rfl td

/-! ## `CLOSE`: concrete `SKJO` quoting comonad -/

/-- Concrete `SKJO` quoting comonad: `CLOSEOF QEQ`. -/
def CLOSE : Completion := app (embed CLOSEOF) QEQ

theorem close_def : CLOSE = app (embed CLOSEOF) QEQ := rfl

theorem closed_close : Completed.Closed CLOSE :=
  Completed.closed_app closed_closeof closed_qeq

theorem id_le_close : I ≤ CLOSE := id_le_closeof QEQ

theorem close_bot : app CLOSE BOT = BOT := closeof_bot QEQ

theorem close_top : app CLOSE TOP = TOP := closeof_top QEQ

theorem close_sup (s t : Completion) :
    app CLOSE (s ⊔ t) = app CLOSE s ⊔ app CLOSE t := closeof_sup QEQ s t

theorem close_enumcode : app CLOSE (embed ENUMCODE) = embed ENUMCODE := by
  refine le_antisymm ?_ ?_
  · rw [close_def, closeof_apply]
    refine sup_le le_rfl ?_
    refine (enumcode_le_iff _ _).mpr fun td => ?_
    rw [closeOfStep_apply]
    refine (enumcode_le_iff _ _).mpr fun tc => ?_
    rw [closeOfInner_apply]
    have hle : app (app QEQ (embed tc.code)) (embed td.code) ≤ I :=
      (qeq_le_qless (isCode_val tc) (isCode_val td)).trans
        (qless_le_identity (isCode_val tc).2 (isCode_val td).2)
    calc app (app (app QEQ (embed tc.code)) (embed td.code)) (app BOX (embed td.code))
        ≤ app I (app BOX (embed td.code)) := Completion.app_mono hle le_rfl
      _ = app BOX (embed td.code) := Completion.identity_apply _
      _ ≤ embed ENUMCODE := ci_le_enumcode (isCode_val td)
  · calc embed ENUMCODE = app I (embed ENUMCODE) := (Completion.identity_apply _).symm
      _ ≤ app CLOSE (embed ENUMCODE) := Completion.app_mono id_le_close le_rfl

private theorem close_ci_le_iff {a : Completion} (ha : IsCode a) (z : Completion) :
    app CLOSE (app BOX a) ≤ z ↔
      ∀ td : HuffmanCode.CodeTerm codeShape,
        app (embed EVAL) a = app (embed EVAL) (embed td.code) →
        app BOX (embed td.code) ≤ z := by
  constructor
  · intro h td heq
    exact (ci_le_closeof_of_eq (isCode_val td) (qeq_eq_id ha (isCode_val td) heq)).trans h
  · intro h
    obtain ⟨ta, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR ha.1 ha.2
    rw [close_def, closeof_apply]
    refine sup_le (h ta rfl) ?_
    refine (enumcode_le_iff _ z).mpr fun td => ?_
    rw [closeOfStep_apply, box_apply, closeOfInner_apply]
    by_cases h1 : app (embed EVAL) (embed ta.code) ≤ app (embed EVAL) (embed td.code)
    · by_cases h2 : app (embed EVAL) (embed td.code) ≤ app (embed EVAL) (embed ta.code)
      · have heq := le_antisymm h1 h2
        rw [qeq_eq_id ha (isCode_val td) heq, Completion.identity_apply]
        exact h td heq
      · rw [qeq_eq_bot_of_not_ge ha (isCode_val td) h2, Completion.bot_apply]
        exact Completion.embed_bot_le _
    · rw [qeq_eq_bot_of_not_le ha (isCode_val td) h1, Completion.bot_apply]
      exact Completion.embed_bot_le _

private theorem close_ci_eq_iSup {a : Completion} (ha : IsCode a) :
    app CLOSE (app BOX a) =
      ⨆ td : HuffmanCode.CodeTerm codeShape,
        ⨆ _ : app (embed EVAL) a = app (embed EVAL) (embed td.code),
          app BOX (embed td.code) := by
  refine le_antisymm ?_ ?_
  · refine (close_ci_le_iff ha _).mpr fun td heq => ?_
    exact le_iSup_of_le td (le_iSup_of_le heq le_rfl)
  · exact iSup_le fun td => iSup_le fun heq =>
      ci_le_closeof_of_eq (isCode_val td) (qeq_eq_id ha (isCode_val td) heq)

theorem close_ci_eval {a : Completion} (ha : IsCode a) :
    app (app CLOSE (app BOX a)) (embed EVAL) = app (embed EVAL) a := by
  refine le_antisymm ?_ ?_
  · rw [close_ci_eq_iSup ha, app_iSup_left]
    refine iSup_le fun td => ?_
    rw [app_iSup_left]
    refine iSup_le fun heq => ?_
    rw [box_apply, heq]
  · calc app (embed EVAL) a = app (app BOX a) (embed EVAL) := (box_apply a _).symm
      _ = app (app I (app BOX a)) (embed EVAL) := by rw [Completion.identity_apply]
      _ ≤ app (app CLOSE (app BOX a)) (embed EVAL) :=
            Completion.app_mono (Completion.app_mono id_le_close le_rfl) le_rfl

theorem close_ci_testcode {a : Completion} (ha : IsCode a) :
    app (app CLOSE (app BOX a)) (embed TESTCODE) = I := by
  refine le_antisymm ?_ ?_
  · rw [close_ci_eq_iSup ha, app_iSup_left]
    refine iSup_le fun td => ?_
    rw [app_iSup_left]
    refine iSup_le fun _ => ?_
    rw [box_apply, (isCode_val td).2]
  · calc I = app (embed TESTCODE) a := ha.2.symm
      _ = app (app BOX a) (embed TESTCODE) := (box_apply a _).symm
      _ = app (app I (app BOX a)) (embed TESTCODE) := by rw [Completion.identity_apply]
      _ ≤ app (app CLOSE (app BOX a)) (embed TESTCODE) :=
            Completion.app_mono (Completion.app_mono id_le_close le_rfl) le_rfl

theorem close_ci_idempotent {a : Completion} (ha : IsCode a) :
    app CLOSE (app CLOSE (app BOX a)) = app CLOSE (app BOX a) := by
  refine le_antisymm ?_ ?_
  · conv_lhs => enter [1]; rw [close_def]
    rw [closeof_apply]
    refine sup_le le_rfl ?_
    refine (enumcode_le_iff _ _).mpr fun td => ?_
    rw [closeOfStep_apply, close_ci_eq_iSup ha, app_iSup_left]
    refine iSup_le fun tc => ?_
    rw [app_iSup_left]
    refine iSup_le fun heq_ac => ?_
    rw [box_apply, closeOfInner_apply]
    by_cases h1 : app (embed EVAL) (embed tc.code) ≤ app (embed EVAL) (embed td.code)
    · by_cases h2 : app (embed EVAL) (embed td.code) ≤ app (embed EVAL) (embed tc.code)
      · have heq_cd := le_antisymm h1 h2
        rw [qeq_eq_id (isCode_val tc) (isCode_val td) heq_cd, Completion.identity_apply]
        exact le_iSup_of_le td (le_iSup_of_le (heq_ac.trans heq_cd) le_rfl)
      · rw [qeq_eq_bot_of_not_ge (isCode_val tc) (isCode_val td) h2, Completion.bot_apply]
        exact Completion.embed_bot_le _
    · rw [qeq_eq_bot_of_not_le (isCode_val tc) (isCode_val td) h1, Completion.bot_apply]
      exact Completion.embed_bot_le _
  · calc app CLOSE (app BOX a) = app I (app CLOSE (app BOX a)) := (Completion.identity_apply _).symm
      _ ≤ app CLOSE (app CLOSE (app BOX a)) := Completion.app_mono id_le_close le_rfl

theorem close_ci_eq {a b : Completion} (ha : IsCode a) (hb : IsCode b)
    (h : app (embed EVAL) a = app (embed EVAL) b) :
    app CLOSE (app BOX a) = app CLOSE (app BOX b) := by
  refine le_antisymm ?_ ?_
  · exact (close_ci_le_iff ha _).mpr fun td htd =>
      ci_le_closeof_of_eq (isCode_val td) (qeq_eq_id hb (isCode_val td) (h.symm.trans htd))
  · exact (close_ci_le_iff hb _).mpr fun td htd =>
      ci_le_closeof_of_eq (isCode_val td) (qeq_eq_id ha (isCode_val td) (h.trans htd))

theorem not_close_ci_le {a b : Completion} (ha : IsCode a) (hb : IsCode b)
    (h : ¬ app (embed EVAL) a ≤ app (embed EVAL) b) :
    ¬ app CLOSE (app BOX a) ≤ app CLOSE (app BOX b) := by
  intro hle
  apply h
  rw [← close_ci_eval ha, ← close_ci_eval hb]
  exact Completion.app_mono hle le_rfl

/-! ## `CAPP`: concrete `SKJO` comonadic application -/

/-- Concrete `SKJO` comonadic application: `λ s t. CLOSE (SAPP s t)`. -/
def CAPP : Completion :=
  comp (app B CLOSE) (embed SAPP)

theorem capp_def : CAPP = comp (app B CLOSE) (embed SAPP) := rfl

theorem capp_apply (s t : Completion) :
    app (app CAPP s) t = app CLOSE (app (app (embed SAPP) s) t) := by
  rw [capp_def, Completion.comp_apply, b_apply]

theorem closed_capp : Completed.Closed CAPP :=
  Completed.closed_app
    (Completed.closed_app (Completed.closed_embed _)
      (Completed.closed_app (Completed.closed_embed _) closed_close))
    closed_sapp

theorem capp_bot : app CAPP BOT = BOT := by
  apply Completion.ext_app; intro t
  rw [capp_apply, sapp_bot, Completion.bot_apply, close_bot]

theorem capp_top : app CAPP TOP = TOP := by
  apply Completion.ext_app; intro t
  rw [capp_apply, sapp_top, Completion.top_apply, close_top]

theorem capp_sup_left (s1 s2 : Completion) :
    app CAPP (s1 ⊔ s2) = app CAPP s1 ⊔ app CAPP s2 := by
  apply Completion.ext_app; intro t
  rw [capp_apply, sapp_sup_left, Completion.sup_app, close_sup, Completion.sup_app,
    capp_apply, capp_apply]

theorem sapp_le_capp : embed SAPP ≤ CAPP := by
  apply Completion.le_of_app_le; intro s
  apply Completion.le_of_app_le; intro t
  rw [capp_apply]
  calc app (app (embed SAPP) s) t = app I (app (app (embed SAPP) s) t) :=
        (Completion.identity_apply _).symm
    _ ≤ app CLOSE (app (app (embed SAPP) s) t) :=
        Completion.app_mono id_le_close le_rfl

theorem capp_enumcode :
    app (app CAPP (embed ENUMCODE)) (embed ENUMCODE) = embed ENUMCODE := by
  refine le_antisymm ?_ ?_
  · rw [capp_apply]
    exact (Completion.app_mono le_rfl sapp_enumcode_le).trans close_enumcode.le
  · apply Completion.le_of_app_le; intro f
    refine (enumcode_le_iff f _).mpr fun t => ?_
    have hi : IsCode (app INR I) := isCode_inr_subLiteral rfl
    have ht : IsCode (embed t.code) := isCode_val t
    have hq : IsCode (app (app (embed QAPP) (app INR I)) (embed t.code)) := isCode_qapp hi ht
    have heval : app (embed EVAL) (app (app (embed QAPP) (app INR I)) (embed t.code)) =
        app (embed EVAL) (embed t.code) := by
      rw [eval_qapp, eval_inr_literal, Completion.identity_apply]
    have hbox_le : app BOX (embed t.code) ≤ app (app CAPP (embed ENUMCODE)) (embed ENUMCODE) := by
      calc app BOX (embed t.code)
          ≤ app CLOSE (app BOX (app (app (embed QAPP) (app INR I)) (embed t.code))) :=
            ci_le_closeof_of_eq ht (qeq_eq_id hq ht heval)
        _ = app CLOSE (app (app (embed SAPP) (app BOX (app INR I))) (app BOX (embed t.code))) := by
            rw [sapp_ci_ci]
        _ ≤ app CLOSE (app (app (embed SAPP) (embed ENUMCODE)) (embed ENUMCODE)) :=
            Completion.app_mono le_rfl (Completion.app_mono
              (Completion.app_mono le_rfl (ci_le_enumcode hi)) (ci_le_enumcode ht))
        _ = app (app CAPP (embed ENUMCODE)) (embed ENUMCODE) := (capp_apply _ _).symm
    calc app f (embed t.code) = app (app BOX (embed t.code)) f := (box_apply _ _).symm
      _ ≤ app (app (app CAPP (embed ENUMCODE)) (embed ENUMCODE)) f :=
            Completion.app_mono hbox_le le_rfl

theorem capp_close_ci {a b : Completion} (ha : IsCode a) (hb : IsCode b) :
    app (app CAPP (app CLOSE (app BOX a))) (app CLOSE (app BOX b)) =
      app CLOSE (app BOX (app (app (embed QAPP) a) b)) := by
  have hab : IsCode (app (app (embed QAPP) a) b) := isCode_qapp ha hb
  refine le_antisymm ?_ ?_
  · rw [capp_apply, ← close_ci_idempotent hab]
    refine Completion.app_mono le_rfl ?_
    apply Completion.le_of_app_le; intro f
    rw [sapp_apply, close_ci_eq_iSup ha, app_iSup_left]
    refine iSup_le fun ta => ?_
    rw [app_iSup_left]
    refine iSup_le fun hta => ?_
    rw [box_apply, Completion.comp_apply, Completion.comp_apply, close_ci_eq_iSup hb, app_iSup_left]
    refine iSup_le fun tb => ?_
    rw [app_iSup_left]
    refine iSup_le fun htb => ?_
    rw [box_apply, b_apply]
    have hq : IsCode (app (app (embed QAPP) (embed ta.code)) (embed tb.code)) :=
      isCode_qapp (isCode_val ta) (isCode_val tb)
    have heq : app (embed EVAL) (app (app (embed QAPP) a) b) =
        app (embed EVAL) (app (app (embed QAPP) (embed ta.code)) (embed tb.code)) := by
      rw [eval_qapp, eval_qapp, hta, htb]
    have hbox : app BOX (app (app (embed QAPP) (embed ta.code)) (embed tb.code)) ≤
        app CLOSE (app BOX (app (app (embed QAPP) a) b)) :=
      ci_le_closeof_of_eq hq (qeq_eq_id hab hq heq)
    calc app f (app (app (embed QAPP) (embed ta.code)) (embed tb.code))
        = app (app BOX (app (app (embed QAPP) (embed ta.code)) (embed tb.code))) f :=
            (box_apply _ _).symm
      _ ≤ app (app CLOSE (app BOX (app (app (embed QAPP) a) b))) f :=
            Completion.app_mono hbox le_rfl
  · rw [capp_apply]
    refine Completion.app_mono le_rfl ?_
    rw [← sapp_ci_ci a b]
    have ha_le : app BOX a ≤ app CLOSE (app BOX a) := by
      calc app BOX a = app I (app BOX a) := (Completion.identity_apply _).symm
        _ ≤ app CLOSE (app BOX a) := Completion.app_mono id_le_close le_rfl
    have hb_le : app BOX b ≤ app CLOSE (app BOX b) := by
      calc app BOX b = app I (app BOX b) := (Completion.identity_apply _).symm
        _ ≤ app CLOSE (app BOX b) := Completion.app_mono id_le_close le_rfl
    exact Completion.app_mono (Completion.app_mono le_rfl ha_le) hb_le

theorem comp_closeof_k (eq : Completion) :
    comp (app (embed CLOSEOF) eq) (embed (Algebra.denote .k)) =
      embed (Algebra.denote .k) ⊔ I := by
  apply Completion.ext_app; intro y
  rw [Completion.comp_apply, closeof_apply, Completion.sup_app, Completion.identity_apply]
  have hstep : app (app (embed closeOfStep) eq) (app (embed (Algebra.denote .k)) y) =
      app (embed (Algebra.denote .k)) y := by
    apply Completion.ext_app; intro d
    rw [closeOfStep_apply, Completion.k_apply, Completion.k_apply]
  rw [hstep, enumcode_k_apply]

theorem closeof_bot_eq :
    app (embed CLOSEOF) BOT = I ⊔ app BOX BOT := by
  apply Completion.ext_app; intro s
  rw [closeof_apply, Completion.sup_app, Completion.identity_apply, box_apply]
  have hstep : app (app (embed closeOfStep) BOT) s =
      app (embed (Algebra.denote .k)) (app s BOT) := by
    apply Completion.ext_app; intro d
    rw [closeOfStep_apply, Completion.k_apply]
    have hinner : app (app (embed closeOfInner) BOT) d = BOT := by
      apply Completion.ext_app; intro c
      rw [closeOfInner_apply, Completion.bot_apply, Completion.bot_apply, Completion.bot_apply]
    rw [hinner]
  rw [hstep, enumcode_k_apply]

theorem closeof_top_eq :
    app (embed CLOSEOF) TOP = I ⊔ app BOX TOP := by
  apply Completion.ext_app; intro s
  rw [closeof_apply, Completion.sup_app, Completion.identity_apply, box_apply]
  have hstep : app (app (embed closeOfStep) TOP) s =
      app (embed (Algebra.denote .k)) (app s TOP) := by
    apply Completion.ext_app; intro d
    rw [closeOfStep_apply, Completion.k_apply]
    have hinner : app (app (embed closeOfInner) TOP) d = TOP := by
      apply Completion.ext_app; intro c
      rw [closeOfInner_apply, Completion.top_apply, Completion.top_apply, Completion.top_apply]
    rw [hinner]
  rw [hstep, enumcode_k_apply]

private theorem enumcode_eq_iSup (f : Completion) :
    app (embed ENUMCODE) f =
      ⨆ td : HuffmanCode.CodeTerm codeShape, app f (embed td.code) :=
  le_antisymm
    ((enumcode_le_iff _ _).mpr fun td =>
      le_iSup (fun t : HuffmanCode.CodeTerm codeShape => app f (embed t.code)) td)
    (iSup_le fun td => (enumcode_le_iff _ _).mp le_rfl td)

theorem closeof_id_bot {eq : Completion} (heq : app eq BOT = BOT) :
    app (app (app (embed CLOSEOF) eq) I) BOT = BOT := by
  rw [closeof_apply, Completion.sup_app, Completion.identity_apply,
    enumcode_eq_iSup, app_iSup_left]
  refine le_antisymm (sup_le le_rfl (iSup_le fun td => ?_)) (Completion.embed_bot_le _)
  rw [closeOfStep_apply, Completion.identity_apply, closeOfInner_apply, heq,
    Completion.bot_apply, Completion.bot_apply]

theorem closeof_k_bot_bot {eq : Completion} (heq : app eq BOT = BOT) :
    app (app (app (app (embed CLOSEOF) eq) (embed (Algebra.denote .k))) BOT) BOT = BOT := by
  rw [closeof_apply, Completion.sup_app, Completion.sup_app, Completion.k_apply,
    enumcode_eq_iSup, app_iSup_left, app_iSup_left]
  refine le_antisymm (sup_le le_rfl (iSup_le fun td => ?_)) (Completion.embed_bot_le _)
  rw [closeOfStep_apply, Completion.k_apply, closeOfInner_apply, heq,
    Completion.bot_apply, Completion.bot_apply]

private theorem y_bot_of_strict {f : Completion} (hf : app f BOT = BOT) :
    app (embed (Algebra.denote .leastFixedPoint)) f = BOT := by
  refine le_antisymm ?_ (Completion.embed_bot_le _)
  refine iSup_le fun a => iSup_le fun b => ?_
  have hb : Behavior.app b.val ⊥ ≤ ⊥ :=
    (Completion.embed_le_iff _ _).mp ((Completion.embed_app_le b.property le_rfl).trans hf.le)
  have hya : Behavior.app a.val b.val ≤ ⊥ :=
    (Behavior.app_mono ((Completion.embed_le_iff _ _).mp a.property) le_rfl).trans
      (Behavior.leastFixedPoint_le b.val ⊥ hb)
  exact (Completion.embed_le_iff _ _).mpr hya

theorem closeof_y_of_strict {eq : Completion} (heq : app eq BOT = BOT) :
    app (app (embed CLOSEOF) eq) (embed (Algebra.denote .leastFixedPoint)) =
      embed (Algebra.denote .leastFixedPoint) := by
  rw [closeof_apply]
  refine le_antisymm (sup_le le_rfl ?_) le_sup_left
  refine (enumcode_le_iff _ _).mpr fun td => ?_
  rw [closeOfStep_apply]
  refine (y_bot_of_strict ?_).le.trans (Completion.embed_bot_le _)
  rw [closeOfInner_apply, heq, Completion.bot_apply, Completion.bot_apply]

theorem closeof_id_div_of_div_qbot {eq : Completion}
    (heq : app (app eq (embed Behavior.div)) (embed QBOT) = TOP) :
    app (app (app (embed CLOSEOF) eq) I) (embed Behavior.div) = TOP := by
  refine le_antisymm (Completion.le_embed_top _) ?_
  rw [closeof_apply, Completion.sup_app]
  refine le_trans ?_ le_sup_right
  obtain ⟨tq, htq⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR
    isCode_qbot.1 isCode_qbot.2
  calc TOP = app TOP (app BOX (embed QBOT)) := (Completion.top_apply _).symm
    _ = app (app (app eq (embed Behavior.div)) (embed QBOT)) (app BOX (embed QBOT)) := by rw [heq]
    _ = app (app (app (embed closeOfInner) eq) (embed QBOT)) (embed Behavior.div) :=
          (closeOfInner_apply eq (embed QBOT) (embed Behavior.div)).symm
    _ = app (app (app (app (embed closeOfStep) eq) I) (embed tq.code)) (embed Behavior.div) := by
          rw [closeOfStep_apply, Completion.identity_apply, ← htq]
    _ ≤ app (app (embed ENUMCODE) (app (app (embed closeOfStep) eq) I)) (embed Behavior.div) :=
          Completion.app_mono ((enumcode_le_iff _ _).mp le_rfl tq) le_rfl

theorem tran_closeof_k_div_of_div_qbot {eq : Completion}
    (heq : app (app eq (embed Behavior.div)) (embed QBOT) = TOP) :
    app (app C (app (app (embed CLOSEOF) eq) (embed (Algebra.denote .k))))
      (embed Behavior.div) = TOP := by
  apply Completion.ext_app; intro y
  rw [Completion.tran_apply, Completion.top_apply]
  refine le_antisymm (Completion.le_embed_top _) ?_
  rw [closeof_apply, Completion.sup_app, Completion.sup_app]
  refine le_trans ?_ le_sup_right
  obtain ⟨tq, htq⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR
    isCode_qbot.1 isCode_qbot.2
  calc TOP = app TOP (app BOX (embed QBOT)) := (Completion.top_apply _).symm
    _ = app (app (app eq (embed Behavior.div)) (embed QBOT)) (app BOX (embed QBOT)) := by rw [heq]
    _ = app (app (app (embed closeOfInner) eq) (embed QBOT)) (embed Behavior.div) :=
          (closeOfInner_apply eq (embed QBOT) (embed Behavior.div)).symm
    _ = app (app (app (app (app (embed closeOfStep) eq) (embed (Algebra.denote .k)))
          (embed tq.code)) y) (embed Behavior.div) := by
          rw [closeOfStep_apply, Completion.k_apply, ← htq]
    _ ≤ app (app (app (embed ENUMCODE) (app (app (embed closeOfStep) eq)
          (embed (Algebra.denote .k)))) y) (embed Behavior.div) :=
          Completion.app_mono (Completion.app_mono
            ((enumcode_le_iff _ _).mp le_rfl tq) le_rfl) le_rfl

private theorem div_eq_top_of_ne_bot {x : Completion} (hx : x ≠ BOT) :
    app (embed Behavior.div) x = TOP := by
  rcases Completed.div_cases x with rfl | h
  · exact (hx rfl).elim
  · exact h

private theorem close_eq_top_of_inner_qbot {s : Completion}
    (h : app s (app (app (embed closeOfInner) QEQ) (embed QBOT)) = TOP) :
    app CLOSE s = TOP := by
  refine le_antisymm (Completion.le_embed_top _) ?_
  rw [close_def, closeof_apply]
  refine le_trans ?_ le_sup_right
  obtain ⟨tq, htq⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR
    isCode_qbot.1 isCode_qbot.2
  calc TOP = app s (app (app (embed closeOfInner) QEQ) (embed QBOT)) := h.symm
    _ = app (app (app (embed closeOfStep) QEQ) s) (embed tq.code) := by
          rw [closeOfStep_apply, ← htq]
    _ ≤ app (embed ENUMCODE) (app (app (embed closeOfStep) QEQ) s) :=
          (enumcode_le_iff _ _).mp le_rfl tq

private theorem qeq_top_of_code_top {x : Completion} (hx : app (embed CODE) x = TOP) :
    app (app QEQ x) (embed QBOT) = TOP := by
  rw [qeq_code, hx, qeq_apply, qless_top_left, Completion.top_apply, Completion.top_apply]

theorem close_a : app CLOSE (embed aConstructor) = TOP := by
  refine close_eq_top_of_inner_qbot (le_antisymm (Completion.le_embed_top _) ?_)
  have hcode : app (embed CODE) (embed Behavior.div) = TOP := by
    refine code_eq_top_of_app_inr_bot_bot (y := TOP) ?_
    have hne : app INR TOP ≠ BOT := by
      intro hbot
      have h1 := congrArg (fun f => app (app f BOT) I) hbot
      have hinr : app (app (app INR TOP) BOT) I = app I TOP := by
        approximate_completion; exact Behavior.inr_apply _ _ _
      rw [hinr, Completion.identity_apply, Completion.bot_apply, Completion.bot_apply] at h1
      exact Completed.not_top_bot h1.le
    rw [div_eq_top_of_ne_bot hne, Completion.top_apply, Completion.top_apply]
  have hcomp : comp (embed Behavior.div) BOT ≤ I := by
    apply Completion.le_of_app_le; intro x
    rw [Completion.comp_apply, Completion.bot_apply, Completed.div_bot]
    exact Completion.embed_bot_le _
  have hpair := Completion.app_mono (Completed.pair_bound hcomp)
    (le_refl (app (app (embed closeOfInner) QEQ) (embed QBOT)))
  rw [Completion.tran_apply, Completion.tran_apply, Completion.identity_apply,
    closeOfInner_apply, qeq_top_of_code_top hcode, Completion.top_apply, Completion.top_apply] at hpair
  exact hpair

theorem close_eval : app CLOSE (embed EVAL) = TOP := by
  refine close_eq_top_of_inner_qbot ?_
  have hcode : app (embed CODE) (comp (embed EVAL) (embed (Algebra.denote .inl))) = TOP := by
    refine code_eq_top_of_app_inr_bot_bot
      (y := app (app (embed (Algebra.denote .pair)) (embed QTOP)) (embed QTOP)) ?_
    rw [Completion.comp_apply, ← qapp_apply, eval_qapp, eval_qtop,
      Completion.top_apply, Completion.top_apply, Completion.top_apply]
  rw [eval_apply, closeOfInner_apply, qeq_top_of_code_top hcode,
    Completion.top_apply, Completion.top_apply]

theorem close_close : app CLOSE CLOSE = TOP := by
  refine close_eq_top_of_inner_qbot (le_antisymm (Completion.le_embed_top _) ?_)
  let f := app (app (embed closeOfInner) QEQ) (embed QBOT)
  have hcode_f : app (embed CODE) f = TOP := by
    refine code_eq_top_of_app_inr_bot_bot (y := embed (Algebra.denote .j)) ?_
    rw [closeOfInner_apply, qeq_top_of_code_top code_inr_j_top,
      Completion.top_apply, Completion.top_apply, Completion.top_apply]
  obtain ⟨tq, htq⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR
    isCode_qbot.1 isCode_qbot.2
  calc TOP = app (app (app QEQ f) (embed QBOT)) (app BOX (embed QBOT)) := by
        rw [qeq_top_of_code_top hcode_f, Completion.top_apply]
    _ = app f f := (closeOfInner_apply QEQ (embed QBOT) f).symm
    _ = app (app (app (embed closeOfStep) QEQ) f) (embed tq.code) := by
          rw [closeOfStep_apply, ← htq]
    _ ≤ app (embed ENUMCODE) (app (app (embed closeOfStep) QEQ) f) :=
          (enumcode_le_iff _ _).mp le_rfl tq
    _ ≤ app CLOSE f := by
          rw [close_def, closeof_apply]; exact le_sup_right

theorem close_div : app CLOSE (embed Behavior.div) = TOP := by
  refine le_antisymm (Completion.le_embed_top _) ?_
  rw [close_def, closeof_apply]
  refine le_trans ?_ le_sup_right
  obtain ⟨tq, htq⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR
    isCode_qbot.1 isCode_qbot.2
  have hne : app (app (embed closeOfInner) QEQ) (embed tq.code) ≠ BOT := by
    intro hbot
    have hq : app (app QEQ (embed tq.code)) (embed tq.code) = I := by
      have h := qeq_eq_id isCode_qbot isCode_qbot rfl
      rwa [htq] at h
    have h1 := congrArg (fun f => app (app f (embed tq.code)) (app (embed (Algebra.denote .k)) TOP)) hbot
    rw [closeOfInner_apply, hq, Completion.identity_apply, box_apply, Completion.k_apply,
      Completion.bot_apply, Completion.bot_apply] at h1
    exact Completed.not_top_bot h1.le
  calc TOP = app (embed Behavior.div) (app (app (embed closeOfInner) QEQ) (embed tq.code)) :=
        (div_eq_top_of_ne_bot hne).symm
    _ = app (app (app (embed closeOfStep) QEQ) (embed Behavior.div)) (embed tq.code) :=
        (closeOfStep_apply QEQ (embed Behavior.div) (embed tq.code)).symm
    _ ≤ app (embed ENUMCODE) (app (app (embed closeOfStep) QEQ) (embed Behavior.div)) :=
        (enumcode_le_iff _ _).mp le_rfl tq

theorem capp_div : app CAPP (embed Behavior.div) = embed Behavior.div := by
  apply Completion.ext_app; intro t
  rcases Completed.div_cases t with rfl | ht
  · rw [capp_apply, Completed.div_bot]
    have hs : app (app (embed SAPP) (embed Behavior.div)) BOT = BOT := by
      apply Completion.ext_app; intro f
      rw [sapp_apply, Completion.bot_apply]
      have hcb : comp BOT (comp (app B f) (embed QAPP)) = BOT := by
        apply Completion.ext_app; intro c
        rw [Completion.comp_apply, Completion.bot_apply, Completion.bot_apply]
      rw [hcb, Completed.div_bot]
    rw [hs, close_bot]
  · rw [ht, capp_apply]
    refine le_antisymm (Completion.le_embed_top _) ?_
    rw [close_def, closeof_apply]
    refine le_trans ?_ le_sup_right
    obtain ⟨tq, htq⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR
      isCode_qbot.1 isCode_qbot.2
    have hne : comp t (comp (app B (app (app (embed closeOfInner) QEQ) (embed tq.code)))
        (embed QAPP)) ≠ BOT := by
      intro hbot
      have htop_inner : comp (app (app (embed closeOfInner) QEQ) (embed tq.code))
          (app (embed QAPP) TOP) = TOP := by
        apply Completion.ext_app; intro d
        rw [Completion.comp_apply, closeOfInner_apply, Completion.top_apply]
        have hcode : app (embed CODE) (app (app (embed QAPP) TOP) d) = TOP := by
          have hc := congrArg (app · d) comp_code_qapp_top
          rwa [Completion.comp_apply, Completion.top_apply] at hc
        have hqeq : app (app QEQ (app (app (embed QAPP) TOP) d)) (embed tq.code) = TOP := by
          rw [qeq_code, hcode, qeq_apply, qless_top_left, Completion.top_apply,
            Completion.top_apply]
        rw [hqeq, Completion.top_apply]
      have h1 := congrArg (app · TOP) hbot
      rw [Completion.comp_apply, Completion.comp_apply] at h1
      change app t (comp (app (app (embed closeOfInner) QEQ) (embed tq.code))
        (app (embed QAPP) TOP)) = app BOT TOP at h1
      rw [htop_inner, Completion.bot_apply] at h1
      have htbot : t = BOT := by
        apply Completion.ext_app; intro y
        rw [Completion.bot_apply]
        exact le_antisymm ((Completion.app_mono le_rfl (Completion.le_embed_top y)).trans h1.le)
          (Completion.embed_bot_le _)
      rw [htbot, Completed.div_bot] at ht
      exact Completed.not_top_bot ht.ge
    calc TOP = app (embed Behavior.div)
          (comp t (comp (app B (app (app (embed closeOfInner) QEQ) (embed tq.code)))
            (embed QAPP))) := (div_eq_top_of_ne_bot hne).symm
      _ = app (app (app (embed SAPP) (embed Behavior.div)) t)
            (app (app (embed closeOfInner) QEQ) (embed tq.code)) := (sapp_apply _ _ _).symm
      _ = app (app (app (embed closeOfStep) QEQ) (app (app (embed SAPP) (embed Behavior.div)) t))
            (embed tq.code) := (closeOfStep_apply _ _ _).symm
      _ ≤ app (embed ENUMCODE) (app (app (embed closeOfStep) QEQ)
            (app (app (embed SAPP) (embed Behavior.div)) t)) :=
          (enumcode_le_iff _ _).mp le_rfl tq

end Hstar.Pomagma.CompletedQuotient
