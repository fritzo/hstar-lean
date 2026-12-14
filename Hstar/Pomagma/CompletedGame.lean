module

public import Hstar.Oracle.ScottGame
public import Hstar.Pomagma.Completed
import Hstar.Oracle.ScottRules
import Hstar.Pomagma.CompletedOrder
import Hstar.Oracle.Semi
import Hstar.Oracle.GameRules
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Completed alternating-game oracle bridges

Thin completed-order lemmas for the structural alternating-game oracle
(`WIN`, `QWIN`, `TESTWIN`) over exact Scott syntax trees (`CODE`, `valid`, `eval`).
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedGame

open Observation Observation.Behavior ScottTree
open Completion (embed app comp)
open Completion.Structural
open Hstar.Pomagma.Completed (Closed additive)

local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOX" => embed (Algebra.denote Term.box)
local notation "PAIR" => embed (Algebra.denote Term.pair)
local notation "INL" => embed (Algebra.denote Term.inl)
local notation "INR" => embed (Algebra.denote Term.inr)
local notation "BOOX" => embed Behavior.rawBoox
local notation "SEMI" => embed Behavior.rawSemi
local notation "CODE'" => embed CODE
local notation "TESTCODE'" => embed TESTCODE
local notation "EVAL'" => embed ScottTree.eval
local notation "RUN'" => embed runCode
local notation "STEP'" => embed r
local notation "ENV'" => embed envelope
local notation "LEAFS'" => embed (tree Term.s)
local notation "LEAFK'" => embed (tree Term.k)
local notation "LEAFJ'" => embed (tree Term.j)
local notation "NODE'" => embed node

/-! ## Closedness (OTerm definability via Diagram universality) -/

private def boxedOracle : OTerm := .app (.const (Algebra.denote .box)) .oracle

private theorem sem_const_eq (b : Behavior) : Semiset.sem (.const b) = embed b :=
  OTerm.osem_const b

private theorem answers_boxedOracle {P : ℕ → Prop} (hp : EffectiveHierarchy.Coanalytic P) :
    Completion.Answers (Semiset.sem boxedOracle) P := by
  classical
  obtain ⟨t, ht⟩ := QLess.semidecide hp
  refine ⟨Algebra.denote t, fun n => ?_⟩
  have hbox : Completion.app (Semiset.sem boxedOracle)
        (embed (Behavior.app (Algebra.denote t) (PartrecCompiler.num n))) =
      Completion.app (embed (Behavior.app (Algebra.denote t) (PartrecCompiler.num n)))
        (Semiset.sem .oracle) := by
    rw [boxedOracle, Semiset.sem_app, sem_const_eq]
    generalize Semiset.sem .oracle = o
    approximate_completion
    exact Behavior.box_apply _ _
  have hsem : QLess.sem QLess.qlessTable (.app t (PartrecCompiler.numTerm n)) =
      Completion.app (embed (Behavior.app (Algebra.denote t) (PartrecCompiler.num n)))
        (Semiset.sem .oracle) := by
    rw [QLess.sem, QLess.meaning,
      ← Completion.app_osem (QLess.directed_approx QLess.qlessTable),
      OTerm.osem_const]
    have harg : Algebra.denote (.app t (PartrecCompiler.numTerm n)) =
        Behavior.app (Algebra.denote t) (PartrecCompiler.num n) := by
      rw [← PartrecCompiler.denote_numTerm]; rfl
    rw [harg]
  rw [hbox, ← hsem, ht n, QLess.verdict]
  split_ifs <;> rfl

private theorem closed_of_diagram {x : Completion} (hx : Completion.Diagram x) : Closed x := by
  obtain ⟨b, hb⟩ := hx.relative (fun _ hp => answers_boxedOracle hp)
  exact ⟨.app (.const b) boxedOracle, by rw [Semiset.sem_app, sem_const_eq, hb]⟩

theorem closed_win : Closed WIN :=
  closed_of_diagram ((game_universal WIN).mp (Completion.Relative.refl WIN))

theorem closed_qwin : Closed QWIN := by
  rw [qwin_eq]
  exact Completed.closed_app (Completed.closed_embed _) closed_win

theorem closed_testwin : Closed TESTWIN :=
  closed_of_diagram ((Completion.Structural.testwin_universal TESTWIN).mp (Completion.Relative.refl TESTWIN))

/-! ## Definitions and callback algebra -/

theorem boox_eq_a_g1_k :
    BOOX = app (embed aConstructor) (app (embed GenericTypes.genStep1) (embed (Algebra.denote .k))) := by
  rw [Completion.app_embed, Completion.app_embed]
  congr 1
  change Behavior.app aConstructor (Algebra.denote .booxTransport) =
    Behavior.app aConstructor (Behavior.app GenericTypes.genStep1 (Algebra.denote .k))
  congr 1
  apply Behavior.ext; intro r
  apply Behavior.ext; intro s
  apply Behavior.ext; intro e
  apply Behavior.ext; intro f
  rw [Behavior.booxTransport_apply, GenericTypes.genStep1]
  have hg := GenericTypes.generatorArrow_apply
    (Behavior.app (Algebra.denote .k) (Algebra.denote .b)) (Algebra.denote .k) r s
  change Behavior.app (Behavior.app (Behavior.app (Behavior.app GenericTypes.generatorArrow
    (Behavior.app (Algebra.denote .k) (Algebra.denote .b))) (Algebra.denote .k)) r) s =
    Behavior.app (Behavior.app (Algebra.denote .typeArrow)
      (Behavior.app (Behavior.app (Behavior.app (Algebra.denote .k) (Algebra.denote .b)) r) s))
      (Behavior.app (Behavior.app (Algebra.denote .k) r) s) at hg
  rw [hg, Behavior.k_apply, Behavior.k_apply]
  change Behavior.app r (Behavior.app e (Algebra.comp s f)) =
    Behavior.app (Behavior.app (TypeConstruction.arrow (Behavior.app (Algebra.denote .b) s) r) e) f
  rw [TypeConstruction.arrow_apply]
  rfl

theorem step_eq_comp : STEP' = comp BOOX RUN' := by
  rw [r, Completed.comp_embed]

theorem run_eq_subs :
    RUN' = app (app (embed (Algebra.denote .s)) TESTCODE') (comp EVAL' CODE') := by
  rw [Completed.comp_embed, Completion.app_embed, Completion.app_embed]
  congr 1
  apply Behavior.ext
  intro x
  rw [run_apply, show Behavior.app ScottTree.eval (Behavior.app CODE x) =
    Behavior.app (Algebra.comp ScottTree.eval CODE) x from (Behavior.comp_apply _ _ _).symm]
  exact (Algebra.s_apply (D := Behavior) _ _ _).symm

theorem additive_win : additive WIN := fun x y => arena.game_additive.2 x y

theorem additive_qwin : additive QWIN := fun x y => qwin_additive.2 x y

theorem win_bot : app WIN BOT = BOT := arena.game_additive.1

theorem qwin_bot : app QWIN BOT = BOT := qwin_additive.1

theorem boox_win : app BOOX WIN = WIN := arena.game_boox

theorem boox_qwin : app BOOX QWIN = QWIN := Completion.Structural.boox_qwin

theorem win_le_env : WIN ≤ app BOX ENV' := by
  rw [Completion.app_embed]
  exact win_envelope

theorem qwin_le_env : QWIN ≤ app BOX (app (app PAIR ENV') ENV') := by
  rw [Completion.app_embed, Completion.app_embed, Completion.app_embed]
  exact qwin_envelope

theorem not_top_le_qwin : ¬ TOP ≤ QWIN := qwin_proper

theorem win_step_le_qwin : app WIN STEP' ≤ QWIN := arena.game_ground

theorem win_comp_code (x : Completion) : app WIN (comp x CODE') = app WIN x := map_cast x

theorem le_win_of_boox_step (x : Completion) (h : app (app BOOX x) STEP' ≤ QWIN) : x ≤ WIN :=
  (game_rule x).mpr h

theorem step_le_qwin_of_box_le_win (x : Completion) (h : app BOX x ≤ WIN) : app STEP' x ≤ QWIN :=
  (boxed x).mp h

theorem box_le_win_of_step_le_qwin (x : Completion) (h : app STEP' x ≤ QWIN) : app BOX x ≤ WIN :=
  (boxed x).mpr h

/-! ## Cast and envelope rejection -/

theorem codeenv_eq : ENV' = app INL TOP ⊔ app INR TOP := by
  rw [envelope, Completion.embed_sup, Completion.app_embed, Completion.app_embed]
  rfl

theorem identity_le_code : I ≤ CODE' := by
  rw [Completion.embed_le_iff]
  apply Algebra.le_of_app_le
  intro x
  change Behavior.app (Algebra.denote Term.identity) x ≤ Behavior.app CODE x
  rw [Behavior.identity_apply]
  exact (data alphabet).isClosure.extensive x

theorem code_bot : app CODE' BOT = BOT := by
  rw [Completion.app_embed, Completion.Structural.bot]

theorem code_top : app CODE' TOP = TOP := by
  rw [Completion.app_embed]
  exact le_antisymm (Completion.le_embed_top _)
    ((Completion.embed_le_iff _ _).mpr ((data alphabet).isClosure.extensive _))

theorem code_idem (x : Completion) : app CODE' (app CODE' x) = app CODE' x := idem x

theorem step_code (x : Completion) : app STEP' (app CODE' x) = app STEP' x := r_cast x

theorem testwin_code (x : Completion) : app TESTWIN (app CODE' x) = app TESTWIN x := testwin_cast x

theorem step_apply (x : Completion) : app STEP' x = app BOOX (app RUN' x) := r_eq x

theorem run_apply' (x : Completion) : app RUN' x = app (app TESTCODE' x) (app EVAL' (app CODE' x)) :=
  run_eq x

theorem testcode_bot : app TESTCODE' BOT = BOT := by
  rw [testcode_apply, code_bot, Completion.app_embed, check, test_bot]

theorem testcode_top : app TESTCODE' TOP = TOP := (error TOP).mpr code_top

theorem testcode_code (x : Completion) : app TESTCODE' (app CODE' x) = app TESTCODE' x := by
  rw [testcode_apply, testcode_apply, idem]

theorem step_bot : app STEP' BOT = BOT := (partial_input testcode_bot).1

theorem testwin_bot : app TESTWIN BOT = BOT := (partial_input testcode_bot).2

theorem semi_testwin (x : Completion) : app SEMI (app TESTWIN x) = app TESTWIN x := by
  rw [TESTWIN, arena.ask_apply]
  approximate_completion
  exact TestingLogic.isClosure_rawSemi.idempotent _

theorem testwin_le_testcode (x : Completion) : app TESTWIN x ≤ app TESTCODE' x := Completion.Structural.testwin_le_testcode x

theorem code_eq_top_of_not_le_env (x : Completion) (h : ¬ x ≤ ENV') : app CODE' x = TOP :=
  reject_outside h

theorem step_eq_top_of_code_top (x : Completion) (h : app CODE' x = TOP) : app STEP' x = TOP :=
  (rejected h).1

theorem testwin_eq_top_of_code_top (x : Completion) (h : app CODE' x = TOP) : app TESTWIN x = TOP :=
  (rejected h).2

theorem step_eq_top_of_run_not_le_box_top (x : Completion)
    (h : ¬ app RUN' x ≤ app BOX TOP) : app STEP' x = TOP := by
  rw [Completion.app_embed] at h
  exact r_output_reject h

/-! ## Readout on arbitrary completed inputs -/

theorem testwin_eq_testcode_of_box_le_win (x : Completion) (h : app BOX x ≤ WIN) :
    app TESTWIN x = app TESTCODE' x := ((membership x).mp h).1

theorem testwin_le_identity_of_box_le_win (x : Completion) (h : app BOX x ≤ WIN) :
    app TESTWIN x ≤ I := ((membership x).mp h).2

theorem box_le_win_of_testwin (x : Completion)
    (h1 : app TESTCODE' x ≤ app TESTWIN x) (h2 : app TESTWIN x ≤ I) : app BOX x ≤ WIN :=
  (bridge x).mpr ⟨h1, h2⟩

/-! ## Two-variable disjunctive choice on canonical trees -/

private theorem canonical_of_fixed_valid {x : Completion}
    (hc : app CODE' x = x) (hv : app TESTCODE' x = I) : ∃ t : Term, x = embed (tree t) := by
  obtain ⟨t, ht⟩ := (passing x).mp hv
  exact ⟨t, hc.symm.trans ht⟩

theorem choice_le_join (x y : Completion)
    (hcx : app CODE' x = x) (hvx : app TESTCODE' x = I)
    (hcy : app CODE' y = y) (hvy : app TESTCODE' y = I)
    (hp : app BOX (app (app PAIR x) y) ≤ QWIN) :
    I ≤ app TESTWIN x ⊔ app TESTWIN y := by
  obtain ⟨t, rfl⟩ := canonical_of_fixed_valid hcx hvx
  obtain ⟨u, rfl⟩ := canonical_of_fixed_valid hcy hvy
  rw [Completion.app_embed, Completion.app_embed, Completion.app_embed] at hp
  have hfork : embed (box (arena.code t)) ≤ WIN ∨ embed (box (arena.code u)) ≤ WIN := by
    rw [← arena.fork_iff t u, ← qwin_eq]
    change embed (box (Algebra.pair (arena.code t) (arena.code u))) ≤ QWIN
    rw [code_eq, code_eq]
    exact hp
  rcases hfork with ht | hu
  · rw [Completion.Structural.testwin_code t, ite_eq_left (by simpa only [code_eq] using ht)]
    exact le_sup_left
  · rw [Completion.Structural.testwin_code u, ite_eq_left (by simpa only [code_eq] using hu)]
    exact le_sup_right

theorem pair_le_qwin_of_join (x y : Completion)
    (hcx : app CODE' x = x) (hvx : app TESTCODE' x = I)
    (hcy : app CODE' y = y) (hvy : app TESTCODE' y = I)
    (hj : I ≤ app TESTWIN x ⊔ app TESTWIN y) :
    app BOX (app (app PAIR x) y) ≤ QWIN := by
  obtain ⟨t, rfl⟩ := canonical_of_fixed_valid hcx hvx
  obtain ⟨u, rfl⟩ := canonical_of_fixed_valid hcy hvy
  rw [Completion.app_embed, Completion.app_embed, Completion.app_embed]
  have hfork : embed (box (arena.code t)) ≤ WIN ∨ embed (box (arena.code u)) ≤ WIN := by
    by_contra h
    push Not at h
    rw [Completion.Structural.testwin_code t, Completion.Structural.testwin_code u,
      ite_eq_right (by simpa only [code_eq] using h.1),
      ite_eq_right (by simpa only [code_eq] using h.2),
      sup_idem] at hj
    exact Plotkin.idB_ne_bot (le_bot_iff.mp ((Completion.embed_le_iff _ _).mp hj))
  have hres : embed (box (Algebra.pair (arena.code t) (arena.code u))) ≤ QWIN := by
    rw [qwin_eq]
    exact (arena.fork_iff t u).mpr hfork
  rw [code_eq, code_eq] at hres
  exact hres

/-! ## Structural data for closed SKJ syntax trees -/

theorem leafs_eq : LEAFS' = app INL (app INL I) := by
  rw [Completion.app_embed, Completion.app_embed]; rfl

theorem leafk_eq : LEAFK' = app INL (app INR (embed (Algebra.denote .k))) := by
  rw [Completion.app_embed, Completion.app_embed]; rfl

theorem leafj_eq : LEAFJ' = app INL (app INR (embed Behavior.falseSelector)) := by
  rw [Completion.app_embed, Completion.app_embed]; rfl

theorem node_eq_comp :
    NODE' = comp (app (embed (Algebra.denote .b)) INR) PAIR := by
  rw [Completion.app_embed, Completed.comp_embed]
  congr 1
  apply Behavior.ext
  intro x
  apply Behavior.ext
  intro y
  rw [Behavior.comp_apply]
  trans Behavior.app (Algebra.denote .inr) (Behavior.app (Behavior.app (Algebra.denote .pair) x) y)
  · unfold node; beta
  · exact (Algebra.b_apply (D := Behavior) _ _ _).symm

theorem node_apply_eq (x y : Completion) :
    app (app NODE' x) y = app INR (app (app PAIR x) y) := by
  rw [node_eq_comp, Completion.comp_apply]
  approximate_completion
  exact Algebra.b_apply (D := Behavior) _ _ _

theorem code_leafs : app CODE' LEAFS' = LEAFS' := by
  rw [Completion.app_embed, cast_code]

theorem code_leafk : app CODE' LEAFK' = LEAFK' := by
  rw [Completion.app_embed, cast_code]

theorem code_leafj : app CODE' LEAFJ' = LEAFJ' := by
  rw [Completion.app_embed, cast_code]

theorem testcode_leafs : app TESTCODE' LEAFS' = I := by
  rw [Completion.app_embed, Completion.Structural.testcode_code]

theorem testcode_leafk : app TESTCODE' LEAFK' = I := by
  rw [Completion.app_embed, Completion.Structural.testcode_code]

theorem testcode_leafj : app TESTCODE' LEAFJ' = I := by
  rw [Completion.app_embed, Completion.Structural.testcode_code]

theorem eval_leafs : app EVAL' LEAFS' = embed (Algebra.denote .s) := by
  rw [Completion.app_embed, execute]

theorem eval_leafk : app EVAL' LEAFK' = embed (Algebra.denote .k) := by
  rw [Completion.app_embed, execute]

theorem eval_leafj : app EVAL' LEAFJ' = embed (Algebra.denote .j) := by
  rw [Completion.app_embed, execute]

private theorem eval_inr_pair_pure (x y : Behavior) :
    Behavior.app ScottTree.eval (Behavior.inr (Algebra.pair x y)) =
      Behavior.app (Behavior.app ScottTree.eval x) (Behavior.app ScottTree.eval y) := by
  have h : Behavior.app ScottTree.eval (Behavior.inr (Algebra.pair x y)) =
      Behavior.app (casesOnCode (Algebra.denote .s) (Algebra.denote .k) (Algebra.denote .j)
        (Behavior.app ScottTree.run ScottTree.eval)) (Behavior.inr (Algebra.pair x y)) := by
    rw [cases_apply]
    unfold ScottTree.eval
    conv_lhs => rw [fixed_unfold]
    beta
  have hr (p : Behavior) : Behavior.app (Behavior.app ScottTree.run ScottTree.eval) p =
      Behavior.app (Behavior.app ScottTree.eval (Behavior.app p (Algebra.denote .k)))
        (Behavior.app ScottTree.eval (Behavior.app p Behavior.falseSelector)) := by
    unfold ScottTree.run; beta
  rw [h, cases_apply, Behavior.inr_apply, hr, pair_k_apply, pair_false_apply]

theorem eval_node (x y : Completion) :
    app EVAL' (app (app NODE' x) y) = app (app EVAL' x) (app EVAL' y) := by
  rw [node_apply_eq]
  approximate_completion
  exact eval_inr_pair_pure _ _

theorem code_node (x y : Completion)
    (hcx : app CODE' x = x) (hvx : app TESTCODE' x = I)
    (hcy : app CODE' y = y) (hvy : app TESTCODE' y = I) :
    app CODE' (app (app NODE' x) y) = app (app NODE' x) y := by
  obtain ⟨t, rfl⟩ := canonical_of_fixed_valid hcx hvx
  obtain ⟨u, rfl⟩ := canonical_of_fixed_valid hcy hvy
  rw [Completion.app_embed, Completion.app_embed, node_apply, Completion.app_embed, cast_code]

theorem testcode_node (x y : Completion)
    (hcx : app CODE' x = x) (hvx : app TESTCODE' x = I)
    (hcy : app CODE' y = y) (hvy : app TESTCODE' y = I) :
    app TESTCODE' (app (app NODE' x) y) = I := by
  obtain ⟨t, rfl⟩ := canonical_of_fixed_valid hcx hvx
  obtain ⟨u, rfl⟩ := canonical_of_fixed_valid hcy hvy
  rw [Completion.app_embed, Completion.app_embed, node_apply, Completion.app_embed, Completion.Structural.testcode_code]

theorem testwin_join_node (x y : Completion)
    (hcx : app CODE' x = x) (hvx : app TESTCODE' x = I)
    (hcy : app CODE' y = y) (hvy : app TESTCODE' y = I) :
    app TESTWIN (app (app NODE' (app (app NODE' LEAFJ') x)) y) =
      app (app TESTWIN x) (app TESTWIN y) := by
  obtain ⟨t, rfl⟩ := canonical_of_fixed_valid hcx hvx
  obtain ⟨u, rfl⟩ := canonical_of_fixed_valid hcy hvy
  simp only [Completion.app_embed, node_apply]
  have hboth := arena.both t u
  simpa only [Completion.Arena.verdict, code_eq] using hboth

end Hstar.Pomagma.CompletedGame
