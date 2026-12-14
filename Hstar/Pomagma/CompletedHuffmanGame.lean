module

public import Hstar.Oracle.HuffmanCode
public import Hstar.Pomagma.Completed
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.FixedPointTest
import Hstar.Oracle.Representation
import Hstar.Oracle.Semantic
import Hstar.Oracle.Semi
import Hstar.Oracle.Total
import Hstar.Pomagma.CompletedOrder
import Hstar.Pomagma.Rules
public import Hstar.Oracle.Bind

/-! # Shape-agnostic completed alternating-game oracle over Huffman codes

Constructs the alternating game (`WIN`, `QWIN`, `TESTWIN`) over any sum-rooted
`HuffmanCode.CodeShape` and proves all completed-order axioms for
`pomagma/theory/codes.theory` and `pomagma/theory/oracle.theory`.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedHuffmanGame

open Observation Observation.Behavior HuffmanCode
open Completion (embed app comp covariantSup covariantSup_eq covariantSup_closed
  bind bind_additive bind_box enumeration enumeration_le enumeration_apply
  enumeration_additive enumeration_proper ruleStep ruleStep_le bind_residual)
open Hstar.ClosedLambda
open Hstar.Pomagma.Completed (Closed additive)
open Hstar.Plotkin (idB id_app idB_ne_bot)

local notation "ap" => Behavior.app
local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOX" => embed (Algebra.denote Term.box)
local notation "PAIR" => embed (Algebra.denote Term.pair)
local notation "INL" => embed (Algebra.denote Term.inl)
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "BOOX" => embed Behavior.rawBoox
local notation "SEMI" => embed Behavior.rawSemi

/-! ## Pure transition, matcher, and game over any `CodeShape` -/

def runCode (s : CodeShape) : Behavior :=
  lam1 ((cst (TESTCODE s) ⋆ v0) ⋆ (cst (eval s) ⋆ (cst (CODE s) ⋆ v0)))

def step (s : CodeShape) : Behavior := Algebra.comp rawBoox (runCode s)

def matchTree (s : CodeShape) : Behavior :=
  lam2 ((cst (TESTCODE s) ⋆ v0) ⋆ (cst (eqCode s) ⋆ (cst (CODE s) ⋆ v1) ⋆ (cst (CODE s) ⋆ v0)))

def either : Behavior := lam2 (cst (Algebra.denote .j) ⋆
  (cst (Algebra.denote .box) ⋆ (cst (Algebra.denote .pair) ⋆ v1 ⋆ v0)) ⋆
  (cst (Algebra.denote .box) ⋆ (cst (Algebra.denote .pair) ⋆ v0 ⋆ v1)))

def extend (s : CodeShape) : Behavior := Algebra.comp (enumCode s) either
def choice (s : CodeShape) : Behavior := box (extend s)

def WIN (s : CodeShape) : Completion :=
  covariantSup (embed (bind (step s))) (embed (choice s))

def QWIN (s : CodeShape) : Completion := app (WIN s) (embed (extend s))

def query (s : CodeShape) : Behavior :=
  lam2 (cst rawSemi ⋆ ((cst (TESTCODE s) ⋆ v0) ⋆ (v1 ⋆ (cst (matchTree s) ⋆ v0))))

def TESTWIN (s : CodeShape) : Completion := app (embed (query s)) (WIN s)

theorem runCode_apply (s : CodeShape) (x : Behavior) :
    ap (runCode s) x = ap (ap (TESTCODE s) x) (ap (eval s) (ap (CODE s) x)) := by
  unfold runCode; beta

theorem matchTree_apply (s : CodeShape) (a x : Behavior) :
    ap (ap (matchTree s) a) x =
      ap (ap (TESTCODE s) x) (ap (ap (eqCode s) (ap (CODE s) a)) (ap (CODE s) x)) := by
  unfold matchTree; beta

theorem choice_apply (s : CodeShape) (x : Completion) :
    app (embed (choice s)) x = app x (embed (extend s)) := by
  approximate_completion
  exact box_apply _ _

theorem query_apply (s : CodeShape) (x a : Completion) :
    app (app (embed (query s)) x) a =
      app SEMI (app (app (embed (TESTCODE s)) a) (app x (app (embed (matchTree s)) a))) := by
  approximate_completion
  unfold query; beta

/-! ## Closedness via Diagram universality -/

private def boxedOracle : OTerm := .app (.const (Algebra.denote .box)) .oracle

private theorem sem_const_eq (b : Behavior) : Semiset.sem (.const b) = embed b :=
  OTerm.osem_const b

private theorem answers_boxedOracle {P : ℕ → Prop} (hp : EffectiveHierarchy.Coanalytic P) :
    Completion.Answers (Semiset.sem boxedOracle) P := by
  classical
  obtain ⟨t, ht⟩ := QLess.semidecide hp
  refine ⟨Algebra.denote t, fun n => ?_⟩
  have hbox : Completion.app (Semiset.sem boxedOracle)
        (embed (ap (Algebra.denote t) (PartrecCompiler.num n))) =
      Completion.app (embed (ap (Algebra.denote t) (PartrecCompiler.num n)))
        (Semiset.sem .oracle) := by
    rw [boxedOracle, Semiset.sem_app, sem_const_eq]
    generalize Semiset.sem .oracle = o
    approximate_completion
    exact Behavior.box_apply _ _
  have hsem : QLess.sem QLess.qlessTable (.app t (PartrecCompiler.numTerm n)) =
      Completion.app (embed (ap (Algebra.denote t) (PartrecCompiler.num n)))
        (Semiset.sem .oracle) := by
    rw [QLess.sem, QLess.meaning,
      ← Completion.app_osem (QLess.directed_approx QLess.qlessTable),
      OTerm.osem_const]
    have harg : Algebra.denote (.app t (PartrecCompiler.numTerm n)) =
        ap (Algebra.denote t) (PartrecCompiler.num n) := by
      rw [← PartrecCompiler.denote_numTerm]; rfl
    rw [harg]
  rw [hbox, ← hsem, ht n, QLess.verdict]
  split_ifs <;> rfl

private theorem closed_of_diagram {x : Completion} (hx : Completion.Diagram x) : Closed x := by
  obtain ⟨b, hb⟩ := hx.relative (fun _ hp => answers_boxedOracle hp)
  exact ⟨.app (.const b) boxedOracle, by rw [Semiset.sem_app, sem_const_eq, hb]⟩

theorem closed_win (s : CodeShape) : Closed (WIN s) :=
  closed_of_diagram (Completion.diagram_covariant (bind (step s)) (choice s)
    (Completion.Relative.refl (WIN s)))

theorem closed_qwin (s : CodeShape) : Closed (QWIN s) := by
  rw [QWIN, ← choice_apply]
  exact Completed.closed_app (Completed.closed_embed _) (closed_win s)

theorem closed_testwin (s : CodeShape) : Closed (TESTWIN s) :=
  closed_of_diagram (Completion.diagram_covariant (bind (step s)) (choice s)
    ⟨query s, rfl⟩)

/-! ## Sum-root code properties in `Completion` -/

variable (l r : CodeShape)
local notation "S" => CodeShape.sum l r
local notation "CODE'" => embed (CODE S)
local notation "TESTCODE'" => embed (TESTCODE S)
local notation "EVAL'" => embed (eval S)
local notation "RUN'" => embed (runCode S)
local notation "STEP'" => embed (step S)
local notation "ENV'" => embed envelope

private theorem nonBin_sum : (CodeShape.sum l r).NonBin := trivial

theorem cast_code (t : CodeTerm S) : ap (CODE S) t.code = t.code :=
  ((data (nonBin_sum l r)).total_encode t).1

theorem testcode_val_pure (t : CodeTerm S) : ap (TESTCODE S) t.code = idB := by
  rw [TESTCODE, Behavior.comp_apply, cast_code]
  exact ((data (nonBin_sum l r)).total_encode t).2

theorem discrete (t u : CodeTerm S) (h : t.code ≤ u.code) : t = u := by
  have hh := Behavior.app_mono (le_refl (ap (eqCode S) t.code)) h
  by_contra hn
  rw [eq_code, eq_code, ite_eq_left rfl, ite_eq_right hn] at hh
  exact idB_ne_bot (le_bot_iff.mp hh)

theorem total_iff (x : Completion) :
    app CODE' x = x ∧ app (embed (test S)) x = I ↔ ∃ t : CodeTerm S, x = embed t.code :=
  (data (nonBin_sum l r)).completed_total_iff (discrete l r) x

theorem extensive (x : Completion) : x ≤ app CODE' x := by
  approximate_completion
  exact (data (nonBin_sum l r)).isClosure.extensive _

theorem idem (x : Completion) : app CODE' (app CODE' x) = app CODE' x := by
  approximate_completion
  exact (data (nonBin_sum l r)).isClosure.idempotent _

theorem valid_apply (x : Completion) :
    app TESTCODE' x = app (embed (test S)) (app CODE' x) := by
  approximate_completion
  exact Behavior.comp_apply _ _ _

theorem passing (x : Completion) :
    app TESTCODE' x = I ↔ ∃ t : CodeTerm S, app CODE' x = embed t.code := by
  rw [valid_apply, ← total_iff, and_iff_right (idem l r _)]

theorem error_iff (x : Completion) : app TESTCODE' x = TOP ↔ app CODE' x = TOP := by
  constructor
  · intro h
    have hl : app (app TESTCODE' x) BOT ≤ app CODE' x := by
      approximate_completion
      rw [TESTCODE, Behavior.comp_apply]
      exact ((cast_iff S _).mp ((data (nonBin_sum l r)).isClosure.idempotent _)).2
    rw [h, Completion.top_apply] at hl
    exact le_antisymm (Completion.le_embed_top _) hl
  · intro h
    rw [valid_apply, h, Completion.app_embed, test_top (nonBin_sum l r)]

theorem cases_code (x : Completion) :
    app TESTCODE' x = BOT ∨ (∃ t : CodeTerm S, app CODE' x = embed t.code) ∨ app CODE' x = TOP := by
  have hsemi : ∀ y : Behavior, TestingLogic.IsSemi (ap (test S) y) := (isTest S).isSemi
  have hv : app TESTCODE' x = ⨆ w : { b : Behavior // embed b ≤ app CODE' x },
      embed (ap (test S) w.val) := by
    conv_lhs => rw [valid_apply, ← Completion.iSup_embed_below (app CODE' x)]
    rw [Completion.app_directed_embed _ (Completion.below_directed _)]
    simp only [Completion.app_embed]
  by_cases ht : ∃ w : { b : Behavior // embed b ≤ app CODE' x }, ap (test S) w.val = Top.top
  · obtain ⟨w, hw⟩ := ht
    refine .inr (.inr ((error_iff l r x).mp (le_antisymm (Completion.le_embed_top _) ?_)))
    rw [hv]
    exact le_iSup_of_le w (by rw [hw])
  · by_cases hi : ∃ w : { b : Behavior // embed b ≤ app CODE' x }, ap (test S) w.val = idB
    · obtain ⟨w, hw⟩ := hi
      have hle : app TESTCODE' x ≤ I := by
        rw [hv]
        refine iSup_le fun u => ?_
        rcases hsemi u.val with h | h | h
        · rw [h]; exact Completion.embed_bot_le _
        · rw [h]
        · exact (ht ⟨u, h⟩).elim
      have hge : I ≤ app TESTCODE' x := by
        rw [hv]
        exact le_iSup_of_le w (by rw [hw])
      exact .inr (.inl ((passing l r x).mp (le_antisymm hle hge)))
    · left
      rw [hv]
      apply le_antisymm _ (Completion.embed_bot_le _)
      refine iSup_le fun u => ?_
      rcases hsemi u.val with h | h | h
      · rw [h]
      · exact (hi ⟨u, h⟩).elim
      · exact (ht ⟨u, h⟩).elim

theorem reject_outside {x : Completion} (h : ¬ x ≤ ENV') : app CODE' x = TOP := by
  have hr : app (embed rawSuum) x = TOP := by
    by_contra hnt
    apply h
    rw [← Completion.iSup_embed_below x]
    refine iSup_le fun a => ?_
    rcases Hstar.PomagmaRules.suum_envelope_or_top a.val with ha | htop
    · exact (Completion.embed_le_iff _ _).mpr ha
    · exfalso; apply hnt
      refine le_antisymm (Completion.le_embed_top _) ?_
      rw [← htop, ← Completion.app_embed]
      exact Completion.app_mono le_rfl a.property
  refine le_antisymm (Completion.le_embed_top _) ?_
  rw [← hr]
  exact Completion.app_mono ((Completion.embed_le_iff _ _).mpr (rawSuum_le_CODE l r)) le_rfl

/-! ## `codes.theory` completed axioms -/

theorem fixes_v_code : app (embed (Algebra.denote .closure)) CODE' = CODE' := by
  rw [Completion.app_embed]
  exact congrArg embed (data (nonBin_sum l r)).isClosure

theorem code_bot : app CODE' BOT = BOT := by
  rw [Completion.app_embed, code_bot_sum]

theorem code_top : app CODE' TOP = TOP := by
  rw [Completion.app_embed]
  exact le_antisymm (Completion.le_embed_top _)
    ((Completion.embed_le_iff _ _).mpr ((data (nonBin_sum l r)).isClosure.extensive _))

theorem rawSuum_eq_a_g1_g1_k :
    rawSuum = ap aConstructor (ap GenericTypes.genStep1
      (ap GenericTypes.genStep1 (Algebra.denote .k))) := by
  change ap aConstructor (Algebra.denote .suumTransport) = _
  congr 1
  apply Behavior.ext; intro rr
  apply Behavior.ext; intro ss
  apply Behavior.ext; intro e
  apply Behavior.ext; intro f
  apply Behavior.ext; intro g
  change ap (ap (ap (Behavior.suumTransport rr ss) e) f) g = _
  rw [Behavior.suumTransport_apply]
  have h1 := GenericTypes.generatorArrow_apply
    (ap (Algebra.denote .k) (Algebra.denote .b))
    (ap (ap GenericTypes.generatorArrow (ap (Algebra.denote .k) (Algebra.denote .b)))
      (Algebra.denote .k)) rr ss
  change ap (ap (ap (ap GenericTypes.generatorArrow _) _) rr) ss =
    ap (ap (Algebra.denote .typeArrow) _) _ at h1
  have h2 := GenericTypes.generatorArrow_apply
    (ap (Algebra.denote .k) (Algebra.denote .b)) (Algebra.denote .k) rr ss
  change ap (ap (ap (ap GenericTypes.generatorArrow _) _) rr) ss =
    ap (ap (Algebra.denote .typeArrow) _) _ at h2
  rw [GenericTypes.genStep1_def, h1]
  change ap rr (ap (ap e (Algebra.comp ss f)) (Algebra.comp ss g)) =
    ap (ap (ap (TypeConstruction.arrow
      (ap (ap (ap (Algebra.denote .k) (Algebra.denote .b)) rr) ss)
      (ap (ap (ap (ap GenericTypes.generatorArrow (ap (Algebra.denote .k) (Algebra.denote .b)))
        (Algebra.denote .k)) rr) ss)) e) f) g
  rw [TypeConstruction.arrow_apply, Behavior.k_apply, h2]
  simp only [Hereditary.inst, Behavior.k_apply]
  change ap rr (ap (ap e (Algebra.comp ss f)) (Algebra.comp ss g)) =
    ap (ap (TypeConstruction.arrow (ap (Algebra.denote .b) ss) rr)
      (ap e (Algebra.comp ss f))) g
  rw [TypeConstruction.arrow_apply]
  rfl

theorem suum_le_code :
    app (embed aConstructor) (app (embed GenericTypes.genStep1)
      (app (embed GenericTypes.genStep1) (embed (Algebra.denote .k)))) ≤ CODE' := by
  rw [Completion.app_embed, Completion.app_embed, Completion.app_embed, ← rawSuum_eq_a_g1_g1_k]
  exact (Completion.embed_le_iff _ _).mpr (rawSuum_le_CODE l r)

theorem codeenv_eq : ENV' = app INL TOP ⊔ app INR TOP := by
  rw [envelope, Completion.embed_sup, Completion.app_embed, Completion.app_embed]
  rfl

theorem code_join_inl_inr' (x y : Completion) :
    app CODE' (app INL x ⊔ app INR y) = TOP := by
  approximate_completion
  exact code_join_inl_inr l r _ _

theorem testcode_bot : app TESTCODE' BOT = BOT := by
  rw [valid_apply, code_bot, Completion.app_embed, test_bot]

theorem testcode_top : app TESTCODE' TOP = TOP := (error_iff l r TOP).mpr (code_top l r)

theorem testcode_code (x : Completion) : app TESTCODE' (app CODE' x) = app TESTCODE' x := by
  rw [valid_apply, valid_apply, idem]

theorem semi_testcode (x : Completion) : app SEMI (app TESTCODE' x) = app TESTCODE' x := by
  approximate_completion
  rw [TESTCODE, Behavior.comp_apply]
  exact (TestingLogic.rawSemi_fixed_iff _).mpr ((isTest S).isSemi _)

theorem code_val (t : CodeTerm S) : app CODE' (embed t.code) = embed t.code := by
  rw [Completion.app_embed, cast_code]

theorem testcode_val (t : CodeTerm S) : app TESTCODE' (embed t.code) = I := by
  rw [Completion.app_embed, testcode_val_pure]

theorem eval_val (t : CodeTerm S) : app EVAL' (embed t.code) = embed t.denote := by
  rw [Completion.app_embed, execute]

theorem canonical_of_fixed_valid {x : Completion}
    (hc : app CODE' x = x) (hv : app TESTCODE' x = I) : ∃ t : CodeTerm S, x = embed t.code := by
  obtain ⟨t, ht⟩ := (passing l r x).mp hv
  exact ⟨t, hc.symm.trans ht⟩

/-! ## Choice, game reflection, and readout -/

private theorem either_apply (a b : Behavior) :
    ap (ap either a) b = box (Algebra.pair a b) ⊔ box (Algebra.pair b a) := by
  have h : ap (ap either a) b =
      ap (ap (Algebra.denote .j) (box (Algebra.pair a b))) (box (Algebra.pair b a)) := by
    unfold either; beta
  rw [h, Behavior.j_apply]

theorem choice_le (p : Behavior → Prop) (z : Completion) :
    app (embed (choice S)) (enumeration p) ≤ z ↔
      ∀ x, p x → ∀ t : CodeTerm S,
        embed (box (Algebra.pair x t.code)) ≤ z ∧ embed (box (Algebra.pair t.code x)) ≤ z := by
  rw [choice_apply, enumeration_apply]
  simp only [iSup_le_iff, extend, Behavior.comp_apply, enum_le, either_apply,
    Completion.embed_sup, sup_le_iff]

theorem choice_proper (p : Behavior → Prop) :
    ¬ TOP ≤ app (embed (choice S)) (enumeration p) := by
  have h (x : Behavior) : embed (box x) ≤ enumeration (fun _ => True) :=
    le_iSup_of_le x (le_iSup_of_le trivial le_rfl)
  exact fun ht => enumeration_proper (fun _ => True) (ht.trans
    ((choice_le l r p _).mpr fun _ _ _ => ⟨h _, h _⟩))

theorem game_le (p : Behavior → Prop)
    (h : ∀ x, embed (ap (step S) x) ≤ app (embed (choice S)) (enumeration p) → p x) :
    WIN S ≤ enumeration p := by
  apply sInf_le
  change ∀ y, app (embed (bind (step S))) y ≤ app (embed (choice S)) (enumeration p) → _
  have hh : ruleStep Set.univ (embed (bind (step S)))
      (app (embed (choice S)) (enumeration p)) ≤ enumeration p := by
    rw [bind_residual _ (choice_proper l r p)]
    exact enumeration_le.mpr fun x hx => le_iSup_of_le x (le_iSup_of_le (h _ hx) le_rfl)
  exact fun y => ruleStep_le.mp hh y (Set.mem_univ _)

theorem proper_bound : ¬ TOP ≤ app (embed (choice S)) (WIN S) :=
  fun ht => choice_proper l r (fun _ => True)
    (ht.trans (Completion.app_mono le_rfl (game_le l r _ fun _ _ => trivial)))

def won (x : Behavior) : Prop := embed (ap (step S) x) ≤ app (embed (choice S)) (WIN S)

theorem game_eq : WIN S = enumeration (won l r) :=
  (covariantSup_eq _ _).trans (bind_residual _ (proper_bound l r))

theorem qwin_eq : QWIN S = app (embed (choice S)) (WIN S) := (choice_apply S (WIN S)).symm

theorem game_rule (y : Completion) :
    y ≤ WIN S ↔ app (app BOOX y) STEP' ≤ QWIN S := by
  rw [qwin_eq]
  have h := (bind_additive (step S)).reflect (embed (choice S)) y
  have hbind : app (embed (bind (step S))) y = app (app BOOX y) STEP' := by
    approximate_completion
    exact Completion.bind_apply _ _
  rwa [← hbind]

theorem boxed (x : Completion) : app BOX x ≤ WIN S ↔ app STEP' x ≤ QWIN S := by
  rw [game_rule]
  have h : app (app BOOX (app BOX x)) STEP' = app STEP' x := by
    approximate_completion
    change ap (ap rawBoox (box _)) _ = _
    rw [Behavior.rawBoox_box, Behavior.box_apply]
  rw [h]

theorem choice_boox (p : Behavior → Prop) :
    app BOOX (app (embed (choice S)) (enumeration p)) ≤
      app (embed (choice S)) (enumeration p) := by
  have ha := Completion.additive_embed Behavior.rawBoox_bot Behavior.rawBoox_preservesJoin
  rw [ha.adjunction, choice_le]
  have h := (choice_le l r p _).mp le_rfl
  intro x hx t
  rw [← ha.adjunction, ← ha.adjunction, Completion.app_embed, Completion.app_embed,
    Behavior.rawBoox_box, Behavior.rawBoox_box]
  exact h _ hx t

theorem step_code_pure (t : CodeTerm S) : ap (step S) t.code = ap rawBoox t.denote := by
  rw [step, Behavior.comp_apply, runCode_apply, testcode_val_pure, id_app, cast_code, execute]

theorem game_eval (t : CodeTerm S) :
    embed (box t.code) ≤ WIN S ↔ embed t.denote ≤ QWIN S := by
  have hbox : embed (box t.code) = app BOX (embed t.code) := (Completion.app_embed _ _).symm
  rw [hbox, boxed, Completion.app_embed, step_code_pure]
  refine ⟨fun h => ((Completion.embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans h,
    fun h => ?_⟩
  refine (Completion.embed_app_le le_rfl h).trans ?_
  rw [qwin_eq, game_eq]
  exact choice_boox l r _

open Classical in
theorem probe_value (t u : CodeTerm S) :
    ap (ap (matchTree S) t.code) u.code = if t = u then idB else ⊥ := by
  rw [matchTree_apply, testcode_val_pure, id_app, cast_code, cast_code, eq_code]

theorem probe_bound {x : Behavior} {z : Completion} (hz : ¬ TOP ≤ z)
    (hx : embed (ap (step S) x) ≤ z) (t : CodeTerm S) :
    ap (ap (matchTree S) t.code) x = ⊥ ∨
      ap (ap (matchTree S) t.code) x = idB ∧ embed t.denote ≤ z := by
  rw [matchTree_apply, cast_code]
  rw [step, Behavior.comp_apply, runCode_apply] at hx
  have h := cases_code l r (embed x)
  simp only [Completion.app_embed] at h
  rcases h with hb | ⟨u, hu⟩ | ht
  · exact .inl (by rw [Completion.embedding.injective hb, Behavior.bot_apply])
  · have hc := Completion.embedding.injective hu
    have hv : ap (TESTCODE S) x = idB := by
      rw [TESTCODE, Behavior.comp_apply, hc]
      exact ((data (nonBin_sum l r)).total_encode u).2
    rw [hv, id_app, hc, eq_code]
    split
    next he =>
      subst u
      rw [hv, id_app, hc, execute] at hx
      exact .inr ⟨rfl, ((Completion.embed_le_iff _ _).mpr (Behavior.rawBoox_extensive _)).trans hx⟩
    next => exact .inl rfl
  · have hv : ap (TESTCODE S) x = Top.top := by
      rw [TESTCODE, Behavior.comp_apply, Completion.embedding.injective ht, test_top (nonBin_sum l r)]
    rw [hv, Behavior.top_apply, Behavior.rawBoox_top] at hx
    exact (hz hx).elim

private def pairCheck (p q : Behavior) : Behavior :=
  lam1 ((cst p ⋆ (v0 ⋆ cst (Algebra.denote .k))) ⋆
    (cst q ⋆ (v0 ⋆ cst Behavior.falseSelector)))

private theorem pairCheck_apply (p q x y : Behavior) :
    ap (pairCheck p q) (Algebra.pair x y) = ap (ap p x) (ap q y) := by
  have h (z : Behavior) : ap (pairCheck p q) z =
      ap (ap p (ap z (Algebra.denote .k))) (ap q (ap z Behavior.falseSelector)) := by
    unfold pairCheck; beta
  rw [h, pair_k_apply, pair_false_apply]

open Classical in
theorem fork_iff (t u : CodeTerm S) :
    embed (box (Algebra.pair t.code u.code)) ≤ QWIN S ↔
      embed (box t.code) ≤ WIN S ∨ embed (box u.code) ≤ WIN S := by
  rw [qwin_eq]
  constructor
  · intro h
    rw [game_eq] at h
    have helim : (∃ x, won l r x ∧ ap (ap (matchTree S) t.code) x ≠ ⊥) ∨
        (∃ x, won l r x ∧ ap (ap (matchTree S) u.code) x ≠ ⊥) := by
      by_contra! hn
      let c := pairCheck (ap (matchTree S) t.code) (ap (matchTree S) u.code)
      have ha := Completion.additive_embed (f := box c) (by rw [box_apply, Behavior.bot_apply])
        (by intro a b; rw [box_apply, Behavior.sup_app, box_apply, box_apply])
      have he : app (embed (box c)) (app (embed (choice S)) (enumeration (won l r))) ≤ BOT := by
        rw [ha.adjunction, choice_le]
        intro x hx v
        rw [← ha.adjunction, ← ha.adjunction]
        simp only [Completion.app_embed, box_apply, c, pairCheck_apply,
          hn.1 x hx, hn.2 x hx, Behavior.bot_apply, probe_value]
        refine ⟨le_rfl, ?_⟩
        split_ifs <;> simp [id_app, Behavior.bot_apply]
      have hh := (Completion.app_mono le_rfl h).trans he
      unfold c at hh
      rw [Completion.app_embed, box_apply, box_apply, pairCheck_apply,
        probe_value, probe_value, ite_eq_left rfl, ite_eq_left rfl, id_app,
        Completion.embed_le_iff] at hh
      exact idB_ne_bot (le_antisymm hh _root_.bot_le)
    rcases helim with ⟨x, hx, hp⟩ | ⟨x, hx, hp⟩
    · exact .inl ((game_eval l r t).mpr (qwin_eq l r ▸ ((probe_bound l r (proper_bound l r) hx t).resolve_left hp).2))
    · exact .inr ((game_eval l r u).mpr (qwin_eq l r ▸ ((probe_bound l r (proper_bound l r) hx u).resolve_left hp).2))
  · have h := (choice_le l r (won l r) _).mp le_rfl
    intro hh
    rw [game_eq]
    rcases hh with ht | hu
    · have hbox : embed (box t.code) = app BOX (embed t.code) := (Completion.app_embed _ _).symm
      rw [hbox, boxed, qwin_eq, Completion.app_embed] at ht
      exact (h _ ht u).1
    · have hbox : embed (box u.code) = app BOX (embed u.code) := (Completion.app_embed _ _).symm
      rw [hbox, boxed, qwin_eq, Completion.app_embed] at hu
      exact (h _ hu t).2

open Classical in
theorem game_readout (t : CodeTerm S) :
    app (WIN S) (embed (ap (matchTree S) t.code)) =
      if embed (box t.code) ≤ WIN S then I else BOT := by
  apply le_antisymm
  · conv_lhs => rw [game_eq, enumeration_apply]
    refine iSup_le fun x => iSup_le fun hx => ?_
    rcases probe_bound l r (proper_bound l r) hx t with hb | ⟨hi, ht⟩
    · rw [hb]; exact Completion.embed_bot_le _
    · rw [hi, ite_eq_left ((game_eval l r t).mpr (qwin_eq l r ▸ ht))]
  · split
    next h =>
      have hh := Completion.app_mono h (le_refl (embed (ap (matchTree S) t.code)))
      rwa [Completion.app_embed, box_apply, probe_value, ite_eq_left rfl] at hh
    next => exact Completion.embed_bot_le _

open Classical in
theorem testwin_code (t : CodeTerm S) :
    app (TESTWIN S) (embed t.code) = if embed (box t.code) ≤ WIN S then I else BOT := by
  rw [TESTWIN, query_apply, Completion.app_embed, testcode_val_pure, Completion.app_embed,
    game_readout, Completion.identity_apply]
  split_ifs <;> rw [Completion.app_embed]
  · exact congrArg embed ((TestingLogic.rawSemi_fixed_iff _).mpr (.inr (.inl rfl)))
  · exact congrArg embed ((TestingLogic.rawSemi_fixed_iff _).mpr (.inl rfl))

/-! ## `oracle.theory` completed axioms -/

theorem step_eq_comp : STEP' = comp BOOX RUN' := by
  rw [step, Completed.comp_embed]

theorem run_eq_subs :
    RUN' = app (app (embed (Algebra.denote .s)) TESTCODE') (comp EVAL' CODE') := by
  rw [Completed.comp_embed, Completion.app_embed, Completion.app_embed]
  congr 1
  apply Behavior.ext; intro x
  rw [runCode_apply, show ap (eval S) (ap (CODE S) x) =
    ap (Algebra.comp (eval S) (CODE S)) x from (Behavior.comp_apply _ _ _).symm]
  exact (Algebra.s_apply (D := Behavior) _ _ _).symm

theorem additive_win : additive (WIN S) := by
  rw [game_eq]
  exact (enumeration_additive _).2

theorem win_bot : app (WIN S) BOT = BOT := by
  rw [game_eq]
  exact (enumeration_additive _).1

theorem boox_qwin : app BOOX (QWIN S) = QWIN S := by
  apply le_antisymm
  · rw [qwin_eq, game_eq]
    exact choice_boox l r _
  · generalize QWIN S = y
    approximate_completion
    exact Behavior.rawBoox_extensive _

theorem qwin_additive_full : Completion.Additive (QWIN S) := by
  have h : QWIN S = enumeration (fun a => embed (box a) ≤ QWIN S) := by
    refine le_antisymm ?_ (enumeration_le.mpr fun _ ha => ha)
    conv_lhs => rw [← boox_qwin l r, ← Completion.iSup_embed_below (QWIN S)]
    rw [Completion.app_directed_embed _ (Completion.below_directed (QWIN S))]
    refine iSup_le fun a => ?_
    rw [Completion.app_embed]
    refine Completion.boox_le ?_ fun b hb => ?_
    · intro he
      exact proper_bound l r (qwin_eq l r ▸ ((congrArg embed he).ge.trans
        ((Completion.embed_app_le le_rfl a.property).trans_eq (boox_qwin l r))))
    · exact le_iSup_of_le b (le_iSup_of_le (((Completion.embed_le_iff _ _).mpr hb).trans
        ((Completion.embed_app_le le_rfl a.property).trans_eq (boox_qwin l r))) le_rfl)
  rw [h]
  exact enumeration_additive _

theorem additive_qwin : additive (QWIN S) := (qwin_additive_full l r).2
theorem qwin_bot : app (QWIN S) BOT = BOT := (qwin_additive_full l r).1

theorem boox_win : app BOOX (WIN S) = WIN S := by
  apply le_antisymm
  · rw [game_eq]
    have ha := Completion.additive_embed Behavior.rawBoox_bot Behavior.rawBoox_preservesJoin
    rw [ha.adjunction, enumeration_le]
    intro x hx
    rw [← ha.adjunction, Completion.app_embed, Behavior.rawBoox_box]
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  · generalize WIN S = y
    approximate_completion
    exact Behavior.rawBoox_extensive _

theorem not_top_le_qwin : ¬ TOP ≤ QWIN S := qwin_eq l r ▸ proper_bound l r

theorem win_step_le_qwin : app (WIN S) STEP' ≤ QWIN S := by
  have h := (game_rule l r (WIN S)).mp le_rfl
  rwa [boox_win] at h

theorem run_eq (x : Completion) :
    app RUN' x = app (app TESTCODE' x) (app EVAL' (app CODE' x)) := by
  approximate_completion
  exact runCode_apply S _

theorem step_apply (x : Completion) : app STEP' x = app BOOX (app RUN' x) := by
  approximate_completion
  exact Behavior.comp_apply _ _ _

theorem step_code (x : Completion) : app STEP' (app CODE' x) = app STEP' x := by
  rw [step_apply, step_apply, run_eq, run_eq, valid_apply, valid_apply, idem]

theorem testwin_code_cast (x : Completion) : app (TESTWIN S) (app CODE' x) = app (TESTWIN S) x := by
  have hm : app (embed (matchTree S)) (app CODE' x) = app (embed (matchTree S)) x := by
    approximate_completion
    apply Behavior.ext; intro y
    rw [matchTree_apply, matchTree_apply,
      show ∀ a, ap (CODE S) (ap (CODE S) a) = ap (CODE S) a from
        (data (nonBin_sum l r)).isClosure.idempotent]
  rw [TESTWIN, query_apply, query_apply, testcode_code, hm]

theorem win_comp_code (x : Completion) : app (WIN S) (comp x CODE') = app (WIN S) x := by
  apply le_antisymm
  · conv_lhs => rw [game_eq, Completion.enumeration_callback]
    refine iSup_le fun a => iSup_le fun ha => ?_
    have h : app BOX (embed a) ≤ WIN S := by
      rw [Completion.app_embed, game_eq]
      exact le_iSup_of_le a (le_iSup_of_le ha le_rfl)
    have hc : app BOX (app CODE' (embed a)) ≤ WIN S := by
      rwa [boxed, step_code, ← boxed]
    rw [Completion.comp_apply, ← Completion.box_eval]
    exact Completion.app_mono hc le_rfl
  · rw [game_eq, Completion.enumeration_callback, Completion.enumeration_callback]
    refine iSup_mono fun a => iSup_mono fun _ => ?_
    rw [Completion.comp_apply]
    exact Completion.app_mono le_rfl (extensive l r _)

theorem partial_input {x : Completion} (h : app TESTCODE' x = BOT) :
    app STEP' x = BOT ∧ app (TESTWIN S) x = BOT := by
  constructor
  · rw [step_apply, run_eq, h, Completion.bot_apply, Completion.app_embed, Behavior.rawBoox_bot]
  · rw [TESTWIN, query_apply, h, Completion.bot_apply, Completion.app_embed,
      (TestingLogic.rawSemi_fixed_iff _).mpr (.inl rfl)]

theorem rejected {x : Completion} (h : app CODE' x = TOP) :
    app STEP' x = TOP ∧ app (TESTWIN S) x = TOP := by
  have hv := (error_iff l r x).mpr h
  constructor
  · rw [step_apply, run_eq, hv, Completion.top_apply, Completion.app_embed, Behavior.rawBoox_top]
  · rw [TESTWIN, query_apply, hv, Completion.top_apply, Completion.app_embed,
      (TestingLogic.rawSemi_fixed_iff _).mpr (.inr (.inr rfl))]

theorem step_bot : app STEP' BOT = BOT := (partial_input l r (testcode_bot l r)).1
theorem testwin_bot : app (TESTWIN S) BOT = BOT := (partial_input l r (testcode_bot l r)).2

theorem semi_testwin (x : Completion) : app SEMI (app (TESTWIN S) x) = app (TESTWIN S) x := by
  rw [TESTWIN, query_apply]
  approximate_completion
  exact TestingLogic.isClosure_rawSemi.idempotent _

theorem testwin_le_testcode (x : Completion) : app (TESTWIN S) x ≤ app TESTCODE' x := by
  rcases cases_code l r x with hb | ⟨t, ht⟩ | htop
  · rw [(partial_input l r hb).2, hb]
  · have hv : app TESTCODE' x = I := (passing l r x).mpr ⟨t, ht⟩
    rw [← testwin_code_cast, ht, testwin_code, hv]
    split_ifs
    · exact le_rfl
    · exact Completion.embed_bot_le _
  · rw [(rejected l r htop).2, (error_iff l r x).mpr htop]

theorem step_eq_top_of_run_not_le_box_top (x : Completion)
    (h : ¬ app RUN' x ≤ app BOX TOP) : app STEP' x = TOP := by
  rw [step_apply]
  by_contra hn
  apply h
  rw [← Completion.iSup_embed_below (app RUN' x)]
  refine iSup_le fun a => ?_
  have hr : embed (ap rawBoox a.val) ≤ app BOOX (app RUN' x) :=
    Completion.embed_app_le le_rfl a.property
  refine ((Completion.embed_le_iff _ _).mpr (Behavior.rawBoox_extensive a.val)).trans ?_
  refine Completion.boox_le ?_ fun b hb => ?_
  · intro he
    exact hn (le_antisymm (Completion.le_embed_top _) ((congrArg embed he).ge.trans hr))
  · rw [Completion.app_embed]
    exact (Completion.embed_le_iff _ _).mpr
      (Behavior.app_mono (le_refl (Algebra.denote Term.box)) _root_.le_top)

theorem win_le_env : WIN S ≤ app BOX ENV' := by
  rw [game_eq, enumeration_le]
  intro a ha
  have h : embed a ≤ ENV' := by
    by_contra hn
    exact not_top_le_qwin l r (((rejected l r (reject_outside l r hn)).1.symm.trans_le
      (by rw [Completion.app_embed, qwin_eq]; exact ha)))
  rw [Completion.app_embed]
  exact (Completion.embed_le_iff _ _).mpr (Behavior.app_mono le_rfl ((Completion.embed_le_iff _ _).mp h))

theorem qwin_le_env : QWIN S ≤ app BOX (app (app PAIR ENV') ENV') := by
  rw [qwin_eq, game_eq, choice_le]
  have hw := win_le_env l r
  intro x hx t
  have hxenv : x ≤ envelope := by
    have hbox : embed (box x) ≤ app BOX ENV' := by
      refine le_trans ?_ hw
      rw [game_eq]
      exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    have hle := Completion.app_mono hbox (le_refl I)
    rw [Completion.app_embed, Completion.app_embed, Completion.app_embed,
      box_apply, show ap (Algebra.denote Term.box) envelope = box envelope from rfl,
      box_apply, Behavior.identity_apply, Behavior.identity_apply, Completion.embed_le_iff] at hle
    exact hle
  have htenv : t.code ≤ envelope := by
    by_contra hn
    have htop := reject_outside l r (x := embed t.code) (by rwa [Completion.embed_le_iff])
    rw [Completion.app_embed, cast_code] at htop
    have hv := testcode_val_pure l r t
    rw [TESTCODE, Behavior.comp_apply, cast_code, Completion.embedding.injective htop,
      test_top (nonBin_sum l r)] at hv
    exact TestingLogic.Verdict.identity_ne_top hv.symm
  rw [Completion.app_embed, Completion.app_embed, Completion.app_embed]
  constructor <;> exact (Completion.embed_le_iff _ _).mpr
    (Behavior.app_mono le_rfl (Behavior.app_mono (Behavior.app_mono le_rfl ‹_›) ‹_›))

theorem membership (x : Completion) :
    app BOX x ≤ WIN S ↔ app (TESTWIN S) x = app TESTCODE' x ∧ app (TESTWIN S) x ≤ I := by
  rcases cases_code l r x with hb | ⟨t, ht⟩ | htop
  · rw [boxed, (partial_input l r hb).1, (partial_input l r hb).2, hb]
    exact ⟨fun _ => ⟨rfl, Completion.embed_bot_le _⟩, fun _ => Completion.embed_bot_le _⟩
  · have hv : app TESTCODE' x = I := (passing l r x).mpr ⟨t, ht⟩
    rw [boxed, ← step_code, ht, ← boxed, ← testwin_code_cast, ht, testwin_code, hv]
    split_ifs with h
    · have hbox : embed (box t.code) = app BOX (embed t.code) := (Completion.app_embed _ _).symm
      rw [hbox] at h
      exact ⟨fun _ => ⟨rfl, le_rfl⟩, fun _ => h⟩
    · have hbox : embed (box t.code) = app BOX (embed t.code) := (Completion.app_embed _ _).symm
      rw [hbox] at h
      refine ⟨fun hw => (h hw).elim, fun ⟨heq, _⟩ => ?_⟩
      exact (idB_ne_bot ((Completion.embedding.injective heq).symm)).elim
  · rw [boxed, (rejected l r htop).1, (rejected l r htop).2, (error_iff l r x).mpr htop]
    refine ⟨fun h => (not_top_le_qwin l r h).elim, fun ⟨_, hle⟩ => ?_⟩
    exact (TestingLogic.Verdict.identity_ne_top (le_antisymm le_top ((Completion.embed_le_iff _ _).mp hle))).elim

theorem testwin_eq_testcode_of_box_le_win (x : Completion) (h : app BOX x ≤ WIN S) :
    app (TESTWIN S) x = app TESTCODE' x := ((membership l r x).mp h).1

theorem testwin_le_identity_of_box_le_win (x : Completion) (h : app BOX x ≤ WIN S) :
    app (TESTWIN S) x ≤ I := ((membership l r x).mp h).2

theorem box_le_win_of_testwin (x : Completion)
    (h1 : app TESTCODE' x ≤ app (TESTWIN S) x) (h2 : app (TESTWIN S) x ≤ I) : app BOX x ≤ WIN S :=
  (membership l r x).mpr ⟨le_antisymm (testwin_le_testcode l r x) h1, h2⟩

theorem choice_le_join (x y : Completion)
    (hcx : app CODE' x = x) (hvx : app TESTCODE' x = I)
    (hcy : app CODE' y = y) (hvy : app TESTCODE' y = I)
    (hp : app BOX (app (app PAIR x) y) ≤ QWIN S) :
    I ≤ app (TESTWIN S) x ⊔ app (TESTWIN S) y := by
  obtain ⟨t, rfl⟩ := canonical_of_fixed_valid l r hcx hvx
  obtain ⟨u, rfl⟩ := canonical_of_fixed_valid l r hcy hvy
  rw [Completion.app_embed, Completion.app_embed, Completion.app_embed] at hp
  rcases (fork_iff l r t u).mp hp with ht | hu
  · rw [testwin_code, ite_eq_left ht]; exact le_sup_left
  · rw [testwin_code, testwin_code, ite_eq_left hu]; exact le_sup_right

theorem pair_le_qwin_of_join (x y : Completion)
    (hcx : app CODE' x = x) (hvx : app TESTCODE' x = I)
    (hcy : app CODE' y = y) (hvy : app TESTCODE' y = I)
    (hj : I ≤ app (TESTWIN S) x ⊔ app (TESTWIN S) y) :
    app BOX (app (app PAIR x) y) ≤ QWIN S := by
  obtain ⟨t, rfl⟩ := canonical_of_fixed_valid l r hcx hvx
  obtain ⟨u, rfl⟩ := canonical_of_fixed_valid l r hcy hvy
  rw [Completion.app_embed, Completion.app_embed, Completion.app_embed]
  refine (fork_iff l r t u).mpr ?_
  by_contra h
  push Not at h
  rw [testwin_code, testwin_code, ite_eq_right h.1, ite_eq_right h.2, sup_idem] at hj
  exact idB_ne_bot (le_bot_iff.mp ((Completion.embed_le_iff _ _).mp hj))

theorem testwin_join_val (t u w : CodeTerm S) (hd : w.denote = t.denote ⊔ u.denote) :
    app (TESTWIN S) (embed w.code) = app (app (TESTWIN S) (embed t.code)) (app (TESTWIN S) (embed u.code)) := by
  have hiff : embed (box w.code) ≤ WIN S ↔
      embed (box t.code) ≤ WIN S ∧ embed (box u.code) ≤ WIN S := by
    rw [game_eval, game_eval, game_eval, hd, Completion.embed_sup, sup_le_iff]
  rw [testwin_code, testwin_code, testwin_code]
  by_cases ht : embed (box t.code) ≤ WIN S <;> by_cases hu : embed (box u.code) ≤ WIN S
  · simp [hiff, ht, hu, Completion.identity_apply]
  · simp [hiff, ht, hu, Completion.identity_apply]
  · simp [hiff, ht, hu, Completion.bot_apply]
  · simp [hiff, ht, hu, Completion.bot_apply]

end Hstar.Pomagma.CompletedHuffmanGame
