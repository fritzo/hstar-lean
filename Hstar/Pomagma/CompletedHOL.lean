module

public import Hstar.HOL.Transfer
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Pomagma.Completed
import Hstar.Pomagma.CompletedOrder

/-! # Completed equations for higher-order logic (HOL)

The local and closed presentations share the same observer and model.
All free variables range over the full observational completion.
-/

@[expose] public noncomputable section
namespace Hstar.Pomagma.CompletedHOL

open Hstar.Observation Hstar.Observation.Completion
open Reflection Projection Unified
open DataTerms (value value_app value_comp)
open CompletedWorkZ2 (ZHD ZTL ZLEFT ZRIGHT ZPUSH ZTRUE ZEQ zpush_apply zeq_apply)
open CompletedWorkZ2Ext (Z2SEQ Z2VALID flat_seq_to_ext)
open Completed (Deterministic deterministic_app)

local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "CB" => embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))
local notation "TRAN(" f ", " g ")" => app (app C f) g
local notation "SUBS(" f ", " g ")" => app (app S f) g
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp

def MACHINE := value TraceTest.machine
def HOLMODEL := value HOL.modelTerm
def LEVELS := value Handoff.levelsTerm

theorem holmodel_valid : Z2VALID HOLMODEL := HOL.named
theorem levels_valid : Z2VALID LEVELS := Handoff.named

private theorem cb_eq : C •ₐ B = CB := app_embed _ _

theorem machine_def :
    MACHINE = (B •ₐ Y) ○ (CB •ₐ ZPUSH) ○ CB ○ (CB •ₐ B) ○ CB ○ C := by
  simp only [MACHINE,TraceTest.machine,value_comp,value_app,CompletedWorkZ2.zpush_def,← cb_eq]
  rfl

theorem congruence :
    Z2SEQ (ZEQ •ₐ ZLEFT •ₐ ZRIGHT) (ZEQ •ₐ SUBS(ZTL, ZLEFT) •ₐ SUBS(ZTL, ZRIGHT)) := by
  rw [zeq_apply,zeq_apply]
  exact Handoff.congruence

theorem state_local (x y : Completion)
    (h : (B •ₐ y) ○ (ZHD •ₐ x) = TRAN(B, y) ○ (ZTL •ₐ x)) :
    (MACHINE •ₐ (ZHD •ₐ x)) ○ TRAN(B, y) = TRAN(B, y) ○ (MACHINE •ₐ (ZTL •ₐ x)) :=
  TraceTest.natural (d := ZHD •ₐ x) (e := ZTL •ₐ x) (r := y) h

theorem state_self (x y : Completion) (h : (B •ₐ y) ○ x = TRAN(B, y) ○ x) :
    (MACHINE •ₐ x) ○ TRAN(B, y) = TRAN(B, y) ○ (MACHINE •ₐ x) :=
  TraceTest.natural (d := x) (e := x) (r := y) h

/-- The three projections of the environment are the two transitions and the state map. -/
theorem state_closed :
    let r := (ZHD ○ ZTL) ○ ZTL
    let e := ZHD ○ ZTL
    let a := (C •ₐ B) ○ r
    Z2SEQ (ZPUSH •ₐ (ZEQ •ₐ SUBS(B ○ B ○ r, ZHD) •ₐ SUBS(B ○ a, e)) •ₐ ZTRUE)
      (ZEQ •ₐ SUBS(B ○ MACHINE ○ ZHD, a) •ₐ SUBS(B ○ a, MACHINE ○ e)) := by
  dsimp only
  rw [zpush_apply,zeq_apply,zeq_apply,CompletedWorkZ2.ztrue_def,zeq_apply]
  apply flat_seq_to_ext
  refine ⟨.push (.atom _ _) (.atom _ _),.atom _ _,fun x h => ?_⟩
  have i := (Flat.holds_atom ..).mp ((Flat.holds_push ..).mp h).1
  apply (Flat.holds_atom ..).mpr
  simp only [subs_apply,Completion.comp_apply] at i ⊢
  exact TraceTest.natural (d := ZHD •ₐ x) (e := ZHD •ₐ (ZTL •ₐ x))
    (r := ZHD •ₐ (ZTL •ₐ (ZTL •ₐ x))) i

private theorem hd_eq : value Formal.first = ZHD := value_app ..
private theorem tl_eq : value Formal.second = ZTL := value_app ..

theorem output (x y : Completion) :
    (B •ₐ TRAN(MACHINE •ₐ x, y)) ○ B =
      TRAN(B, TRAN(MACHINE •ₐ x, y)) ○ (MACHINE •ₐ (C •ₐ ZTL)) ○ (CB •ₐ ZHD) := by
  have h := Projection.output_eq x y
  rw [TraceTest.test_machine,relabelOp,pre,value_comp,value_app,value_app,value_app,
    value_app,hd_eq,tl_eq] at h
  rw [← cb_eq]
  exact h

theorem holmodel_upper : ¬ TOP ≤ HOLMODEL := HOL.bounds.1
theorem holmodel_lower : ¬ HOLMODEL ≤ BOT := HOL.bounds.2
theorem model_upper (x : Completion) : ¬ TOP ≤ HOLMODEL •ₐ x := (HOL.applied x).1
theorem model_lower (x : Completion) : ¬ HOLMODEL •ₐ x ≤ BOT := (HOL.applied x).2

theorem machine_upper : ¬ TOP ≤ MACHINE := machine_bounds.1
theorem machine_lower : ¬ MACHINE ≤ BOT := machine_bounds.2
theorem transition_upper (x : Completion) : ¬ TOP ≤ MACHINE •ₐ x := (one_arg x).1
theorem transition_lower (x : Completion) : ¬ MACHINE •ₐ x ≤ BOT := (one_arg x).2
theorem recorder_upper (x y : Completion) : ¬ TOP ≤ MACHINE •ₐ x •ₐ y := (two_args x y).1
theorem recorder_lower (x y : Completion) : ¬ MACHINE •ₐ x •ₐ y ≤ BOT := (two_args x y).2
theorem trace_upper (x y : Completion) : ¬ TOP ≤ MACHINE •ₐ x •ₐ y •ₐ TOP := (three ..).1
theorem trace_lower (x y : Completion) : ¬ MACHINE •ₐ x •ₐ y •ₐ BOT ≤ BOT := (three ..).2
theorem reflect_order (x y : Completion) (h : MACHINE •ₐ x ≤ MACHINE •ₐ y) : x ≤ y :=
  (machine_order x y).mp h

private def joinFree : Term → Bool
  | .s | .k => true
  | .app f x => joinFree f && joinFree x
  | .j => false

private theorem det {t : Term} (h : joinFree t = true) : Deterministic (value t) := by
  induction t with
  | s => exact Completed.deterministic_s
  | k => exact Completed.deterministic_k
  | j => contradiction
  | app f x i j =>
    rw [joinFree,Bool.and_eq_true] at h
    rw [value_app]
    exact deterministic_app (i h.1) (j h.2)

theorem machine_det : Deterministic MACHINE := det (t := TraceTest.machine) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem holmodel_det : Deterministic HOLMODEL := det (t := HOL.modelTerm) (by decide +kernel)

theorem machine_nstrict : MACHINE •ₐ BOT ≠ BOT := fun h => transition_lower BOT h.le
theorem transition_nstrict (x : Completion) : MACHINE •ₐ x •ₐ BOT ≠ BOT :=
  fun h => recorder_lower x BOT h.le
theorem recorder_nstrict (x y : Completion) : MACHINE •ₐ x •ₐ y •ₐ BOT ≠ BOT :=
  fun h => trace_lower x y h.le
theorem trace_strict (x y z : Completion) : MACHINE •ₐ x •ₐ y •ₐ z •ₐ BOT = BOT :=
  (fourth ..).1
theorem holmodel_nstrict : HOLMODEL •ₐ BOT ≠ BOT := CompletedWorkZ2Ext.z2_form_nstrict holmodel_valid.1

theorem transition_det {x : Completion} (h : Deterministic x) : Deterministic (MACHINE •ₐ x) :=
  deterministic_app machine_det h

theorem recorder_det {x y : Completion} (h : Deterministic x) (i : Deterministic y) :
    Deterministic (MACHINE •ₐ x •ₐ y) := deterministic_app (transition_det h) i

theorem trace_det {x y z : Completion} (h : Deterministic x) (i : Deterministic y)
    (j : Deterministic z) : Deterministic (MACHINE •ₐ x •ₐ y •ₐ z) :=
  deterministic_app (recorder_det h i) j

/-- Reading the first output detects an arbitrary output program. -/
theorem recorder_counterexample (x : Completion) : ¬ Deterministic (MACHINE •ₐ x •ₐ TOP) := by
  intro h
  have i := deterministic_app (deterministic_app h Completed.deterministic_bot)
    Completed.deterministic_k
  apply Completed.deterministic_not_top_le i
  rw [MACHINE,TraceTest.machine_at,TraceTest.unfold,Horn.pair_at,k_apply,top_apply]

theorem transition_counterexample : ¬ Deterministic (MACHINE •ₐ TOP) := by
  intro h
  have i := deterministic_app (det (t := Formal.first) (by decide))
    (deterministic_app (deterministic_app (det (t := Formal.second) (by decide))
      (deterministic_app (deterministic_app h (det (t := .identity) (by decide)))
        Completed.deterministic_bot)) Completed.deterministic_bot)
  apply Completed.deterministic_not_top_le i
  rw [MACHINE,recover,top_apply,top_apply]

/-! ## A closed sentence ignores its environment

Equality of decoded truth values alone would not suffice for determinism.
We compare the actual programs, including under the binders.
-/

open Shallow.Basis (push_at hd_pair tl_pair)
open Reflection.FirstOrder (Form realize fresh)

private theorem deny_eq (p : Term) (x y : Completion)
    (h : ∀ a, value p •ₐ pair a x = value p •ₐ pair a y) :
    value (Flat.Spell.deny p) •ₐ x = value (Flat.Spell.deny p) •ₐ y := by
  simp only [Flat.Spell.deny,value_comp,value_app,Completion.comp_apply]
  have k : value Reflection.Finite.unc •ₐ value p •ₐ x = value Reflection.Finite.unc •ₐ value p •ₐ y := by
    apply ext_app
    intro a
    rw [Reflection.Finite.unc_at,Reflection.Finite.unc_at,h]
  rw [k]

private theorem neg_eq (p : Term) (x y : Completion) (h : value p •ₐ x = value p •ₐ y) :
    value (Flat.Spell.neg p) •ₐ x = value (Flat.Spell.neg p) •ₐ y := by
  apply deny_eq
  intro a
  rw [Direct.tail_at,Direct.tail_at,h]

private theorem spell_eq {n : ℕ} (p : Form n) (v : Fin n → Term) (x y : Completion)
    (h : realize v x = realize v y) : value (p.spell v) •ₐ x = value (p.spell v) •ₐ y := by
  induction p generalizing x y with
  | eq a b =>
    rw [Form.spell,Flat.Spell.atom,value_comp,Reflection.Finite.value_push,
      Completion.comp_apply,Completion.comp_apply,push_at,push_at,
      a.evaluate_at,b.evaluate_at,a.evaluate_at,b.evaluate_at,h]
  | meet _ _ i j =>
    rw [Form.spell,Reflection.Finite.value_push,push_at,push_at,i v x y h,j v x y h]
  | neg _ i => exact neg_eq _ x y (i v x y h)
  | all _ i =>
    apply deny_eq
    intro a
    apply neg_eq
    apply i
    funext k
    cases k using Fin.cases with
    | zero =>
      change value Formal.first •ₐ _ = value Formal.first •ₐ _
      rw [Work.first_value,hd_pair,hd_pair]
    | succ k =>
      change value ((v k).comp Formal.second) •ₐ _ = value ((v k).comp Formal.second) •ₐ _
      rw [Direct.tail_at,Direct.tail_at]
      exact congrFun h k

open Reflection.Work in
private theorem packed (p : Form 0) :
    value (FirstOrder.Key.term p) = value p.term :=
  (equations (List.Subset.refl (core false)) (FirstOrder.Key.conversion p)).sound (core_certified false)

theorem model_constant (x y : Completion) : HOLMODEL •ₐ x = HOLMODEL •ₐ y := by
  rw [HOLMODEL,HOL.modelTerm,packed]
  exact spell_eq _ _ x y (funext fun k => k.elim0)

theorem model_det (x : Completion) : Deterministic (HOLMODEL •ₐ x) := by
  rw [model_constant x BOT]
  exact deterministic_app holmodel_det Completed.deterministic_bot

theorem model_strict (x : Completion) : HOLMODEL •ₐ x •ₐ BOT = BOT := by
  rw [HOLMODEL,HOL.modelTerm,packed,FirstOrder.Form.term,Representation.linked,Form.spell,
    Reflection.Finite.value_push,push_at,Horn.pair_at,bot_apply,bot_apply]

/-- Match the printed facts after introducing their variables. Keep both large
sentences folded during dispatch. -/
macro "verifyHOLFact" : tactic => `(tactic| with_reducible first
  | exact congruence
  | exact holmodel_valid
  | exact state_closed
  | exact output _ _
  | exact machine_def
  | exact holmodel_upper
  | exact holmodel_lower
  | exact model_upper _
  | exact model_lower _
  | exact machine_upper
  | exact machine_lower
  | exact transition_upper _
  | exact transition_lower _
  | exact recorder_upper _ _
  | exact recorder_lower _ _
  | exact trace_upper _ _
  | exact trace_lower _ _
  | exact machine_det
  | exact holmodel_det
  | exact model_det _
  | exact machine_nstrict
  | exact transition_nstrict _
  | exact recorder_nstrict _ _
  | exact holmodel_nstrict
  | exact model_strict _
  | exact levels_valid)

/-- Match the conditional rows after introducing their hypotheses. -/
macro "verifyHOLImpl" : tactic => `(tactic| with_reducible first
  | apply state_local <;> assumption
  | apply state_self <;> assumption
  | apply reflect_order <;> assumption)

end Hstar.Pomagma.CompletedHOL
