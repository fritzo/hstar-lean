module

public import Hstar.HOL.Presentation
import Hstar.HOL.Retraction
import Hstar.Oracle.CompletedClosure
import Hstar.Pomagma.Types
import Hstar.Pomagma.CompletedWorkZ2Bounds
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


open CompletedWorkZ2 (ZALL ZIMP ZNEG ZDENY zall_apply zimp_apply)
local notation "CI" => embed (Algebra.denote Term.box)
local notation "K" => embed (Algebra.denote Term.k)
local notation "INL" => embed (Algebra.denote Term.inl)
local notation "INR" => embed (Algebra.denote Term.inr)

def ZIFF := SUBS(S ○ (B •ₐ ZPUSH) ○ ZIMP, C •ₐ ZIMP)
def ZGUARD := (B •ₐ ZALL) ○ ZIMP ○ TRAN(ZEQ, CI ○ ZHD) ○ TRAN(S, ZHD) ○ (B •ₐ ZTL)

theorem ziff_def : ZIFF = SUBS(S ○ (B •ₐ ZPUSH) ○ ZIMP, C •ₐ ZIMP) := rfl
theorem zguard_def :
    ZGUARD = (B •ₐ ZALL) ○ ZIMP ○ TRAN(ZEQ, CI ○ ZHD) ○ TRAN(S, ZHD) ○ (B •ₐ ZTL) := rfl

theorem ziff_apply (x y : Completion) :
    ZIFF •ₐ x •ₐ y = ZPUSH •ₐ (ZIMP •ₐ x •ₐ y) •ₐ (ZIMP •ₐ y •ₐ x) := by
  rw [ZIFF,subs_apply,Completion.comp_apply,subs_apply,Completion.comp_apply,tran_apply]
  change (ZPUSH ○ (ZIMP •ₐ x)) •ₐ y •ₐ _ = _
  rw [Completion.comp_apply]

theorem zguard_apply (x y : Completion) :
    ZGUARD •ₐ x •ₐ y =
      ZALL •ₐ (ZIMP •ₐ (ZEQ •ₐ SUBS(ZTL ○ x, ZHD) •ₐ (CI ○ ZHD)) •ₐ y) := by
  simp only [ZGUARD,Completion.comp_apply,tran_apply]
  exact Completion.comp_apply ..

def read : HOL.Presentation.Code → Completion
  | .hd => ZHD
  | .tl => ZTL
  | .box => CI
  | .dot a b => read a ○ read b
  | .call a b => SUBS(read a, read b)
  | .zero a => INR ○ read a
  | .negative a => INL ○ read a
  | .reject a => ZDENY •ₐ read a
  | .atom a b => ZEQ •ₐ read a •ₐ read b
  | .both a b => ZPUSH •ₐ read a •ₐ read b
  | .imp a b => ZIMP •ₐ read a •ₐ read b
  | .iff a b => ZIFF •ₐ read a •ₐ read b
  | .guard a b => ZGUARD •ₐ read a •ₐ read b

def MACHINE := value TraceTest.machine
def HOLMODEL := value HOL.Presentation.model
def LEVELS := value Handoff.levelsTerm

theorem holmodel_valid : Z2VALID HOLMODEL := HOL.Presentation.model_valid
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

open HOL.Presentation in
theorem read_eq (c : HOL.Presentation.Code) : read c = value c.expand := by
  have all (p q : Term) : value (implies p q) = ZIMP •ₐ value p •ₐ value q := by
    rw [implies,neg_at,Reflection.Finite.value_push,neg_at,zimp_apply]
    rfl
  induction c <;>
    simp only [read,HOL.Presentation.Code.expand,HOL.Presentation.right,HOL.Presentation.left,ziff_apply,zguard_apply,zall_apply,← hd_eq,← tl_eq,
      *,deny_at,neg_at,Work.atom_value,Reflection.Finite.value_push,Formal.pointwise,
      value_comp,value_app,zpush_apply,zeq_apply] <;> rfl

theorem holmodel_def : HOLMODEL = read HOL.Presentation.Code.sentence := by
  rw [read_eq, HOL.Presentation.Code.exact,HOLMODEL]

/- The prefix equation, stated with the finite dictionary so checking an
instance requires no evaluation of the formula compiler. -/
set_option maxRecDepth 8192 in
theorem sentence_def : HOLMODEL =
    (INL ○ (ZDENY •ₐ ((ZPUSH •ₐ ((ZGUARD •ₐ (ZHD ○ ZTL)) •ₐ ((ZGUARD •ₐ ((ZHD ○ ZTL) ○ ZTL)) •ₐ
    ((ZIMP •ₐ ((ZGUARD •ₐ (((ZHD ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZIFF •ₐ (INR ○ SUBS(SUBS((ZHD ○ (((ZHD
    ○ ZTL) ○ ZTL) ○ ZTL)), ((ZHD ○ ZTL) ○ ZTL)), ZHD))) •ₐ (INR ○ SUBS(SUBS((ZHD ○ (((ZHD ○ ZTL) ○
    ZTL) ○ ZTL)), (ZHD ○ ZTL)), ZHD))))) •ₐ ((ZEQ •ₐ (ZHD ○ ZTL)) •ₐ ZHD))))) •ₐ ((ZPUSH •ₐ
    ((ZGUARD •ₐ (ZHD ○ ZTL)) •ₐ (INL ○ ((ZGUARD •ₐ ((ZHD ○ ZTL) ○ ZTL)) •ₐ (INL ○ ((ZGUARD •ₐ
    (((ZHD ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZGUARD •ₐ ((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZIFF •ₐ
    (INR ○ SUBS(SUBS(((ZHD ○ ZTL) ○ ZTL), (ZHD ○ ZTL)), ZHD))) •ₐ ((ZEQ •ₐ (((ZHD ○ ZTL) ○ ZTL) ○
    ZTL)) •ₐ ZHD))))))))) •ₐ ((ZPUSH •ₐ ((ZGUARD •ₐ (ZHD ○ ZTL)) •ₐ ((ZGUARD •ₐ ((ZHD ○ ZTL) ○
    ZTL)) •ₐ (INL ○ ((ZGUARD •ₐ (((ZHD ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ (INL ○ ((ZGUARD •ₐ ((((ZHD ○ ZTL)
    ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZGUARD •ₐ (((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZIFF •ₐ
    (INR ○ SUBS(SUBS(((ZHD ○ ZTL) ○ ZTL), (ZHD ○ ZTL)), ZHD))) •ₐ (INL ○ ((ZIMP •ₐ (INL ○ (INR ○
    SUBS(SUBS(((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL), (ZHD ○ ZTL)), ZHD)))) •ₐ (INR ○
    SUBS(SUBS((((ZHD ○ ZTL) ○ ZTL) ○ ZTL), (ZHD ○ ZTL)), ZHD))))))))))))) •ₐ ((ZPUSH •ₐ ((ZGUARD
    •ₐ (ZHD ○ ZTL)) •ₐ ((ZGUARD •ₐ ((ZHD ○ ZTL) ○ ZTL)) •ₐ (INL ○ ((ZGUARD •ₐ (((ZHD ○ ZTL) ○ ZTL)
    ○ ZTL)) •ₐ (INL ○ ((ZGUARD •ₐ ((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZGUARD •ₐ (((((ZHD ○
    ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZIFF •ₐ (INR ○ SUBS(SUBS(((ZHD ○ ZTL) ○ ZTL), (ZHD ○
    ZTL)), ZHD))) •ₐ (INL ○ ((ZGUARD •ₐ ((((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ
    (INL ○ ((ZPUSH •ₐ (INR ○ SUBS(SUBS((((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL), ((ZHD ○ ZTL) ○
    ZTL)), ZHD))) •ₐ (INR ○ SUBS(SUBS(((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL), (ZHD ○ ZTL)),
    ZHD))))))))))))))) •ₐ ((ZPUSH •ₐ (INL ○ ((ZGUARD •ₐ (ZHD ○ ZTL)) •ₐ (INL ○ ((ZPUSH •ₐ (INL ○
    ((ZGUARD •ₐ ((ZHD ○ ZTL) ○ ZTL)) •ₐ (INL ○ ((ZPUSH •ₐ (INR ○ SUBS(SUBS((ZHD ○ ((ZHD ○ ZTL) ○
    ZTL)), (ZHD ○ ZTL)), ZHD))) •ₐ ((ZGUARD •ₐ (((ZHD ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ (INL ○ (INR ○
    SUBS(SUBS((ZHD ○ (((ZHD ○ ZTL) ○ ZTL) ○ ZTL)), (ZHD ○ ZTL)), ZHD))))))))) •ₐ ((ZGUARD •ₐ ((ZHD
    ○ ZTL) ○ ZTL)) •ₐ ((ZIMP •ₐ (INR ○ SUBS(SUBS((ZHD ○ ((ZHD ○ ZTL) ○ ZTL)), (ZHD ○ ZTL)), ZHD)))
    •ₐ (INL ○ ((ZGUARD •ₐ (((ZHD ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ (INL ○ ((ZPUSH •ₐ (INR ○ SUBS(SUBS((ZHD
    ○ (((ZHD ○ ZTL) ○ ZTL) ○ ZTL)), ((ZHD ○ ZTL) ○ ZTL)), ZHD))) •ₐ ((ZGUARD •ₐ ((((ZHD ○ ZTL) ○
    ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZIFF •ₐ (INR ○ SUBS(SUBS((ZHD ○ ((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)),
    (ZHD ○ ZTL)), ZHD))) •ₐ ((ZIMP •ₐ (INL ○ (INR ○ SUBS(SUBS((ZHD ○ ((((ZHD ○ ZTL) ○ ZTL) ○ ZTL)
    ○ ZTL)), ((ZHD ○ ZTL) ○ ZTL)), ZHD)))) •ₐ ((ZEQ •ₐ ZHD) •ₐ ((ZHD ○ ZTL) ○ ZTL))))))))))))))))
    •ₐ ((ZPUSH •ₐ ((ZGUARD •ₐ (ZHD ○ ZTL)) •ₐ (INL ○ ((ZGUARD •ₐ ((ZHD ○ ZTL) ○ ZTL)) •ₐ (INL ○
    ((ZGUARD •ₐ (((ZHD ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZIFF •ₐ (INR ○ SUBS(SUBS((ZHD ○ (((ZHD ○ ZTL) ○
    ZTL) ○ ZTL)), (ZHD ○ ZTL)), ZHD))) •ₐ ((ZGUARD •ₐ ((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ
    ((ZIMP •ₐ (INR ○ SUBS(SUBS((ZHD ○ ((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)), (ZHD ○ ZTL)), ZHD)))
    •ₐ (INL ○ ((ZGUARD •ₐ (((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ (INL ○ ((ZPUSH •ₐ (INR ○
    SUBS(SUBS((ZHD ○ (((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)), ((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○
    ZTL)), ZHD))) •ₐ (INR ○ SUBS(SUBS((ZHD ○ (((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)), ZHD),
    (ZHD ○ ZTL)))))))))))))))) •ₐ ((ZPUSH •ₐ ((ZGUARD •ₐ (ZHD ○ ZTL)) •ₐ (INL ○ ((ZGUARD •ₐ ((ZHD
    ○ ZTL) ○ ZTL)) •ₐ (INL ○ ((ZPUSH •ₐ ((ZGUARD •ₐ (((ZHD ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZGUARD •ₐ
    ((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZPUSH •ₐ ((ZIMP •ₐ (INR ○ SUBS(SUBS((((ZHD ○ ZTL) ○
    ZTL) ○ ZTL), (ZHD ○ ZTL)), ZHD))) •ₐ (INL ○ ((ZGUARD •ₐ (((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○
    ZTL)) •ₐ (INL ○ (INR ○ SUBS(SUBS((((ZHD ○ ZTL) ○ ZTL) ○ ZTL), ((ZHD ○ ZTL) ○ ZTL)), ZHD)))))))
    •ₐ ((ZIMP •ₐ (INR ○ SUBS(SUBS(((ZHD ○ ZTL) ○ ZTL), (ZHD ○ ZTL)), ZHD))) •ₐ ((ZPUSH •ₐ (INR ○
    SUBS(SUBS((((ZHD ○ ZTL) ○ ZTL) ○ ZTL), (ZHD ○ ZTL)), ZHD))) •ₐ ((ZGUARD •ₐ (((((ZHD ○ ZTL) ○
    ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZPUSH •ₐ ((ZIMP •ₐ (INR ○ SUBS(SUBS((((ZHD ○ ZTL) ○ ZTL) ○
    ZTL), ((ZHD ○ ZTL) ○ ZTL)), ZHD))) •ₐ ((ZEQ •ₐ (ZHD ○ ZTL)) •ₐ ZHD))) •ₐ ((ZIMP •ₐ (INR ○
    SUBS(SUBS(((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL), ((ZHD ○ ZTL) ○ ZTL)), ZHD))) •ₐ (INL ○ (INR ○
    SUBS(SUBS((ZHD ○ (((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)), (ZHD ○ ZTL)), ZHD))))))))))))
    •ₐ ((ZGUARD •ₐ (((ZHD ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ (INL ○ ((ZGUARD •ₐ ((((ZHD ○ ZTL) ○ ZTL) ○ ZTL)
    ○ ZTL)) •ₐ (INL ○ ((ZGUARD •ₐ (((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ ((ZIFF •ₐ (INR ○
    SUBS(SUBS((ZHD ○ (((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)), (ZHD ○ ZTL)), ZHD))) •ₐ (INL ○
    ((ZGUARD •ₐ ((((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)) •ₐ (INL ○ ((ZPUSH •ₐ (INR ○
    SUBS(SUBS((ZHD ○ ((((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL)), (((ZHD ○ ZTL) ○ ZTL) ○
    ZTL)), ZHD))) •ₐ (INR ○ SUBS(SUBS(((((ZHD ○ ZTL) ○ ZTL) ○ ZTL) ○ ZTL), ZHD), (ZHD ○
    ZTL))))))))))))))))))) •ₐ ((ZEQ •ₐ SUBS(ZRIGHT, ZLEFT)) •ₐ (CI ○ ZLEFT))))))))))) := by
  rw [holmodel_def]
  rfl

private theorem applied (x : Completion) : Separated (HOLMODEL •ₐ x) :=
  Handoff.valid_applied holmodel_valid x

theorem holmodel_upper : ¬ TOP ≤ HOLMODEL := (applied BOT).before.1
theorem holmodel_lower : ¬ HOLMODEL ≤ BOT := (applied BOT).before.2
theorem model_upper (x : Completion) : ¬ TOP ≤ HOLMODEL •ₐ x := (applied x).1
theorem model_lower (x : Completion) : ¬ HOLMODEL •ₐ x ≤ BOT := (applied x).2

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
theorem holmodel_det : Deterministic HOLMODEL := det (t := HOL.Presentation.model) (by decide +kernel)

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

open HOL.Presentation in
private theorem spell_eq {n : ℕ} (p : Form n) (v : Fin n → Term) (x y : Completion)
    (h : realize v x = realize v y) : value (encode v p) •ₐ x = value (encode v p) •ₐ y := by
  induction v,p using encode.induct generalizing x y <;> rw [encode] <;> try assumption
  · split <;> simp only [HOL.Presentation.right,Flat.Spell.atom,value_comp,Reflection.Finite.value_push,
      Completion.comp_apply,push_at,FirstOrder.Exp.evaluate_at,h,value_app,ScottData.vk]
  · split <;> simp only [HOL.Presentation.right,Flat.Spell.atom,value_comp,Reflection.Finite.value_push,
      Completion.comp_apply,push_at,FirstOrder.Exp.evaluate_at,h,value_app,ScottData.vk]
  · simp only [Flat.Spell.atom,value_comp,Reflection.Finite.value_push,
      Completion.comp_apply,push_at,FirstOrder.Exp.evaluate_at,h]
  · rename_i i j
    unfold implies
    apply neg_eq
    rw [Reflection.Finite.value_push,push_at,push_at,i _ _ h,neg_eq _ x y (j _ _ h)]
  · rename_i i
    rw [HOL.Presentation.left,value_comp,Completion.comp_apply,Completion.comp_apply,i _ _ h]
  · rename_i i j
    rw [Reflection.Finite.value_push,push_at,push_at,i _ _ h,j _ _ h]
  · rename_i i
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
      simp only [realize,fresh,Fin.cases_succ,Direct.tail_at]
      exact congrFun h k

theorem model_constant (x y : Completion) : HOLMODEL •ₐ x = HOLMODEL •ₐ y := by
  rw [HOLMODEL,HOL.Presentation.model,HOL.Presentation.left,value_comp,
    Completion.comp_apply,Completion.comp_apply]
  congr 1
  apply deny_eq
  intro a
  apply spell_eq
  funext k
  cases k using Fin.cases with
  | zero =>
    change value Formal.first •ₐ _ = value Formal.first •ₐ _
    rw [Work.first_value,hd_pair,hd_pair]
  | succ k => exact k.elim0

theorem model_det (x : Completion) : Deterministic (HOLMODEL •ₐ x) := by
  rw [model_constant x BOT]
  exact deterministic_app holmodel_det Completed.deterministic_bot

theorem model_strict (x : Completion) : HOLMODEL •ₐ x •ₐ BOT = BOT := by
  have i (a u v : Completion) : INL •ₐ a •ₐ u •ₐ v = u •ₐ a := by
    approximate_completion
    exact Behavior.inl_apply _ _ _
  apply ext_app
  intro v
  rw [HOLMODEL,HOL.Presentation.model,HOL.Presentation.left,value_comp,Completion.comp_apply]
  change INL •ₐ _ •ₐ BOT •ₐ v = _
  rw [i,bot_apply,bot_apply]


/-! ## Arity of the two logical abbreviations

After two arguments and an environment a biconditional returns a pair.
For the guarded universal, six arguments expose the body of the universal
and three more expose the pair in the implication.
-/

open CompletedWorkZ2 (det_comp det_b det_c det_zhd det_ztl det_ci det_zall det_zpush det_zeq
  det_zimp zall_at zimp_at zpush_at)
open Completed (deterministic_s)

theorem ziff_det : Deterministic ZIFF :=
  deterministic_app (deterministic_app deterministic_s (det_comp deterministic_s
    (det_comp (deterministic_app det_b det_zpush) det_zimp))) (deterministic_app det_c det_zimp)

theorem zguard_det : Deterministic ZGUARD :=
  det_comp (deterministic_app det_b det_zall) (det_comp det_zimp
    (det_comp (deterministic_app (deterministic_app det_c det_zeq) (det_comp det_ci det_zhd))
      (det_comp (deterministic_app (deterministic_app det_c deterministic_s) det_zhd)
        (deterministic_app det_b det_ztl))))

private theorem separatedPair (a b : Completion) : Separated (pair a b) := by
  have d : ¬ TOP ≤ BOT := fun h => Behavior.bot_ne_top
    (le_antisymm _root_.bot_le ((embed_le_iff _ _).mp h))
  constructor
  · intro h
    have i := app_mono h (le_refl BOT)
    rw [top_apply,Horn.pair_at,bot_apply,bot_apply] at i
    exact d i
  intro h
  have i := app_mono h (le_refl TOP)
  rw [bot_apply,Horn.pair_at,top_apply,top_apply] at i
  exact d i

theorem iff_boundary (x y e : Completion) : Separated (ZIFF •ₐ x •ₐ y •ₐ e) := by
  rw [ziff_apply,zpush_at]
  exact separatedPair ..

theorem guard_boundary (x y e a b c d f g h i j : Completion) :
    Separated (ZGUARD •ₐ x •ₐ y •ₐ e •ₐ a •ₐ b •ₐ c •ₐ d •ₐ f •ₐ g •ₐ h •ₐ i •ₐ j) := by
  rw [zguard_apply,zall_at,zimp_at]
  exact separatedPair ..

theorem iff_strict (x y e : Completion) : ZIFF •ₐ x •ₐ y •ₐ e •ₐ BOT = BOT := by
  rw [ziff_apply,zpush_at,CompletedWorkZ2.pair_at,bot_apply,bot_apply]

theorem guard_strict (x y e a b c d f g h i j : Completion) :
    ZGUARD •ₐ x •ₐ y •ₐ e •ₐ a •ₐ b •ₐ c •ₐ d •ₐ f •ₐ g •ₐ h •ₐ i •ₐ j •ₐ BOT = BOT := by
  rw [zguard_apply,zall_at,zimp_at,CompletedWorkZ2.pair_at,bot_apply,bot_apply]

theorem guard_data (x y e : Completion) : Separated (ZGUARD •ₐ x •ₐ y •ₐ e) :=
  (guard_boundary x y e BOT BOT BOT BOT BOT BOT BOT BOT BOT).before.before.before.before.before.before.before.before.before

/-! ## Direct sequent rules -/

open CompletedWorkZ2Ext
local notation "I" => embed (Algebra.denote Term.identity)
local notation "F" => embed Behavior.falseSelector
local notation "BOOL" => embed Behavior.boolCast
local notation "TBL" => (ZPUSH •ₐ ZHD •ₐ ZTL)

theorem substitution {p : Completion} (hp : Z2FORM p) :
    Z2SEQ (ZPUSH •ₐ (ZEQ •ₐ ZLEFT •ₐ ZRIGHT) •ₐ
      (ZNEG •ₐ (ZNEG •ₐ (p ○ (ZPUSH •ₐ ZRIGHT •ₐ ZTL))))) (p ○ (ZPUSH •ₐ ZLEFT •ₐ ZTL)) := by
  simp only [zpush_apply,zeq_apply]
  have k := z2_seq_of_push (z2_replace hp)
  have a := (form_push_iff.mp k.1).1
  have b := z2_seq_of_push (z2_dne (form_push_iff.mp k.1).2)
  exact z2_seq_trans (z2_seq_pair (z2_seq_left a b.1)
    (z2_seq_trans (z2_seq_right a b.1) b)) k

theorem retract_le (r s : Completion) (h : r ○ s ≤ I) :
    (s ○ r) ○ (s ○ r) ≤ s ○ r := by
  apply le_of_app_le
  intro x
  have a := app_mono h (le_refl (r •ₐ x))
  simp only [Completion.comp_apply,Completion.identity_apply] at a ⊢
  exact app_mono le_rfl a

theorem range_fixed (r s : Completion) (h : r ○ s = I) : (s ○ r) ○ s = s := by
  apply ext_app
  intro x
  rw [Completion.comp_apply,Completion.comp_apply,(HOL.cancel_iff r s).mp h]

theorem range_project (r s : Completion) (h : r ○ s = I) : (s ○ r) ○ (s ○ r) = s ○ r :=
  HOL.Cancels.idempotent h

theorem range_seq (r s : Completion) (h : r ○ s = I) :
    Z2VALID (ZEQ •ₐ ((s ○ r) ○ (s ○ r)) •ₐ (s ○ r)) := by
  rw [zeq_apply]
  exact (HOL.retract_export r s ((HOL.sequent ..).mpr h)).2

theorem fixed_cast (a f : Completion) (ha : embed (Algebra.denote Term.closure) •ₐ a = a)
    (h : Z2SEQ (ZEQ •ₐ a •ₐ I) (ZEQ •ₐ f •ₐ I)) : f ○ a = a := by
  rw [zeq_apply,zeq_apply] at h
  apply ext_app
  intro x
  rw [Completion.comp_apply]
  have e := (holds_atom ..).mp (h.2.2 (a •ₐ x) ((holds_atom ..).mpr (by
    rw [Completion.identity_apply]
    exact Completion.idempotent ha x)))
  rwa [Completion.identity_apply] at e

private theorem table_eq : value HOL.table = TBL := by
  rw [HOL.table,Reflection.Finite.value_push,hd_eq,tl_eq,zpush_apply]
  rfl

theorem table_intro (f g : Completion) (k : f •ₐ K = g •ₐ K) (j : f •ₐ F = g •ₐ F) :
    TBL •ₐ f = TBL •ₐ g := by
  rw [← table_eq,HOL.table_at,HOL.table_at,value_app]
  change pair (f •ₐ K) (f •ₐ (K •ₐ I)) = pair (g •ₐ K) (g •ₐ (K •ₐ I))
  rw [app_embed]
  exact congrArg₂ pair k j

theorem table_cast (f g : Completion) (h : TBL •ₐ f = TBL •ₐ g)
    (a : f •ₐ BOT = g •ₐ BOT) (b : f •ₐ TOP = g •ₐ TOP) : f ○ BOOL = g ○ BOOL := by
  rw [← table_eq,HOL.table_iff] at h
  apply ext_app
  intro x
  rw [Completion.comp_apply,Completion.comp_apply]
  have i : BOOL •ₐ (BOOL •ₐ x) = BOOL •ₐ x := by
    approximate_completion
    exact Behavior.boolCast_idempotent _
  rcases (HOL.bool_fixed _).mp i with e|e|e
  · rwa [e]
  · exact h _ e
  rwa [e]

/-- The four-point cast in the smaller signature. -/
abbrev four :=
  (embed (Algebra.denote Term.intersection)) •ₐ
    ((embed Behavior.aConstructor) •ₐ ((CB •ₐ SUBS(B ○ B ○ CB, CB)) ○ B ○ B ○ B)) •ₐ
    SUBS(SUBS(I, TRAN(TRAN(I, K), TOP)), TRAN(TRAN(I, TOP), F))

theorem four_eq : four = BOOL := by
  rw [four,Behavior.boolCast_eq_p,Behavior.rawBoool_eq_abind]
  simp only [Completed.comp_embed,app_embed]

theorem table_four (f g : Completion) (h : TBL •ₐ f = TBL •ₐ g)
    (a : f •ₐ BOT = g •ₐ BOT) (b : f •ₐ TOP = g •ₐ TOP) : f ○ four = g ○ four := by
  rw [four_eq]
  exact table_cast f g h a b

theorem state_free (d e : Completion) :
    Z2SEQ (ZEQ •ₐ ((CB •ₐ d) ○ B) •ₐ ((CB •ₐ e) ○ CB))
      (ZEQ •ₐ ((B •ₐ (MACHINE •ₐ d)) ○ CB) •ₐ ((CB •ₐ (MACHINE •ₐ e)) ○ CB)) := by
  rw [zeq_apply,zeq_apply,← cb_eq]
  refine ⟨form_atom _ _,form_atom _ _,fun r h => (holds_atom ..).mpr ?_⟩
  have i := (holds_atom ..).mp h
  simp only [Completion.comp_apply,tran_apply] at i ⊢
  exact TraceTest.natural (d := d) (e := e) (r := r) i

/-- The guard compares both selectors and both endpoints before casting. -/
theorem four_seq :
    Z2SEQ (ZPUSH •ₐ (ZEQ •ₐ (TBL ○ ZHD) •ₐ (TBL ○ ZTL)) •ₐ
      (ZPUSH •ₐ (ZEQ •ₐ SUBS(ZHD, BOT) •ₐ SUBS(ZTL, BOT)) •ₐ
        (ZEQ •ₐ SUBS(ZHD, TOP) •ₐ SUBS(ZTL, TOP))))
      (ZEQ •ₐ ((CB •ₐ four) ○ ZHD) •ₐ ((CB •ₐ four) ○ ZTL)) := by
  simp only [zeq_apply,zpush_apply]
  refine ⟨form_push_iff.mpr ⟨form_atom _ _,form_push_iff.mpr ⟨form_atom _ _,form_atom _ _⟩⟩,
    form_atom _ _,fun e h => ?_⟩
  simp only [holds_push,holds_atom,Completion.comp_apply,subs_apply,bot_apply,top_apply,
    ← cb_eq,tran_apply] at h ⊢
  exact table_four _ _ (by rw [zpush_at,zpush_at]; exact h.1) h.2.1 h.2.2

theorem table_pair (f : Completion) :
    TBL •ₐ f = embed (Algebra.denote Term.pair) •ₐ (f •ₐ K) •ₐ (f •ₐ F) := by
  rw [← table_eq,HOL.table_at,value_app]
  change pair (f •ₐ K) (f •ₐ (K •ₐ I)) = _
  rw [app_embed]
  rfl

theorem zero_sequent (d f : Completion)
    (h : Z2SEQ (INR ○ f ○ ZTL) (INR ○ f ○ SUBS(d ○ ZHD, ZTL))) :
    Z2SEQ (INR ○ f) (ZEQ •ₐ (MACHINE •ₐ d •ₐ f) •ₐ (MACHINE •ₐ d •ₐ BOT)) := by
  rw [zeq_apply]
  refine ⟨z2_form_inr f,form_atom _ _,fun x i => ?_⟩
  rw [holds_zero] at i
  rw [holds_atom,MACHINE,TraceTest.machine_at,TraceTest.machine_at,← TraceTest.test_at,
    ← TraceTest.test_at,TraceTest.test_eq]
  intro l
  induction l generalizing x with
  | nil => rw [TraceTest.run,i,bot_apply]
  | cons a l ih =>
    apply ih
    have u := h.2.2 (pair a x)
    rw [holds_zero,holds_zero,Completion.comp_apply,Completion.comp_apply,subs_apply,
      Completion.comp_apply,← hd_eq,← tl_eq,Work.first_value,Work.second_value,hd_pair,tl_pair] at u
    exact u i

/-! ## Scott numerals without a set-theoretic witness

A value belongs to the observable domain if agreement on the entire trace
implies agreement there. One universal binder supplies both test functions.
-/

open Cut (numeral num_inj)
local notation "PAIR" => embed (Algebra.denote Term.pair)
local notation "NUMS" => TRAN(MACHINE •ₐ (K •ₐ INR), K)
local notation "ADD" => (Y •ₐ ((PAIR •ₐ I) ○ (B •ₐ (B •ₐ INR))))
local notation "MUL" => (Y ○ (B •ₐ (PAIR •ₐ K)) ○ B ○ ADD)

abbrev numeric :=
  ZALL •ₐ (ZIMP •ₐ (ZEQ •ₐ (NUMS ○ ZLEFT) •ₐ (NUMS ○ ZRIGHT)) •ₐ
    (ZEQ •ₐ SUBS(ZLEFT, ZTL) •ₐ SUBS(ZRIGHT, ZTL)))

private theorem hd (x y : Completion) : ZHD •ₐ pair x y = x := by
  rw [← hd_eq,Work.first_value,hd_pair]

private theorem tl (x y : Completion) : ZTL •ₐ pair x y = y := by
  rw [← tl_eq,Work.second_value,tl_pair]

theorem numeric_form : Z2FORM numeric := by
  rw [numeric,zeq_apply,zeq_apply]
  exact form_all (form_imp (form_atom _ _) (form_atom _ _))

theorem numeric_iff (e : Completion) : Holds numeric e ↔ ∃ i, e = numeral i := by
  have key : NUMS = value numbers := by
    simp only [numbers,observe,next,value_app]
    rfl
  rw [numeric,zeq_apply,zeq_apply,key,holds_all (form_imp (form_atom _ _) (form_atom _ _)),
    ← Arithmetic.number_iff]
  simp only [holds_imp (form_atom _ _) (form_atom _ _),holds_atom,
    CompletedWorkZ2.ZLEFT,CompletedWorkZ2.ZRIGHT,Completion.comp_apply,subs_apply,hd,tl]
  constructor
  · intro h f g
    simpa only [hd,tl,FirstOrder.concrete] using h (pair f g)
  exact fun h x => h _ _

theorem numeric_zero : Z2VALID (numeric ○ (K •ₐ K)) := by
  refine ⟨form_pull numeric_form _,fun e => ?_⟩
  rw [holds_dot,k_apply,numeric_iff]
  exact ⟨0,rfl⟩

theorem numeric_succ : Z2SEQ numeric (numeric ○ INR) := by
  refine ⟨numeric_form,form_pull numeric_form _,fun e h => ?_⟩
  obtain ⟨n,rfl⟩ := (numeric_iff _).mp h
  rw [holds_dot,numeric_iff]
  exact ⟨_,succ_at n⟩

private theorem add_at (m n : ℕ) : ADD •ₐ numeral m •ₐ numeral n = numeral (m+n) := by
  have h := read_add m n
  simp only [addition,fold,post,value_app,value_comp] at h
  exact h

private theorem mul_at (m n : ℕ) : MUL •ₐ numeral m •ₐ numeral n = numeral (m*n) := by
  have h := Compact.read_product m n
  simp only [Compact.product,addition,fold,post,value_app,value_comp] at h
  exact h

private theorem binary (f : Completion) (op : ℕ → ℕ → ℕ)
    (h : ∀ m n, f •ₐ numeral m •ₐ numeral n = numeral (op m n)) :
    Z2SEQ (ZPUSH •ₐ (numeric ○ ZHD) •ₐ (numeric ○ ZTL))
      (numeric ○ SUBS(f ○ ZHD, ZTL)) := by
  rw [zpush_apply]
  refine ⟨form_push_iff.mpr ⟨form_pull numeric_form _,form_pull numeric_form _⟩,
    form_pull numeric_form _,fun e i => ?_⟩
  rw [holds_push,holds_dot,holds_dot,numeric_iff,numeric_iff] at i
  obtain ⟨⟨m,a⟩,⟨n,b⟩⟩ := i
  rw [holds_dot,numeric_iff,subs_apply,Completion.comp_apply,a,b]
  exact ⟨_,h m n⟩

theorem numeric_add : Z2SEQ (ZPUSH •ₐ (numeric ○ ZHD) •ₐ (numeric ○ ZTL))
    (numeric ○ SUBS(ADD ○ ZHD, ZTL)) := binary _ (· + ·) add_at

theorem numeric_mul : Z2SEQ (ZPUSH •ₐ (numeric ○ ZHD) •ₐ (numeric ○ ZTL))
    (numeric ○ SUBS(MUL ○ ZHD, ZTL)) := binary _ (· * ·) mul_at

/-- Test every smaller numeral. The projections give the candidate and gap. -/
abbrev smaller :=
  ZIMP •ₐ (numeric ○ ZLEFT) •ₐ (ZIMP •ₐ (numeric ○ ZRIGHT) •ₐ
    (ZIMP •ₐ (ZEQ •ₐ (ZHD ○ ZTL) •ₐ (INR ○ SUBS(ADD ○ ZLEFT, ZRIGHT))) •ₐ
      (INR ○ SUBS(ZTL ○ ZTL, ZLEFT))))

theorem smaller_form : Z2FORM smaller := by
  rw [smaller,zeq_apply]
  exact form_imp (form_pull numeric_form _) (form_imp (form_pull numeric_form _)
    (form_imp (form_atom _ _) (z2_form_inr _)))

theorem smaller_iff (f : Completion) (n : ℕ) :
    Holds (ZALL •ₐ smaller) (pair (numeral n) f) ↔ ∀ i < n, f •ₐ numeral i = BOT := by
  rw [holds_all smaller_form,smaller,zeq_apply]
  simp only [holds_imp (form_pull numeric_form _) (form_imp (form_pull numeric_form _)
      (form_imp (form_atom _ _) (z2_form_inr _))),
    holds_imp (form_pull numeric_form _) (form_imp (form_atom _ _) (z2_form_inr _)),
    holds_imp (form_atom _ _) (z2_form_inr _),holds_atom,holds_dot numeric,holds_zero,numeric_iff,
    CompletedWorkZ2.ZLEFT,CompletedWorkZ2.ZRIGHT,Completion.comp_apply,subs_apply,hd,tl]
  constructor
  · intro h i l
    let j := n - (i + 1)
    have e : n = i+j+1 := by unfold j; omega
    have a := h (pair (numeral i) (numeral j))
    simp only [hd,tl,add_at,show ∀ k, INR •ₐ numeral k = numeral (k+1) from succ_at] at a
    exact a ⟨i,rfl⟩ ⟨j,rfl⟩ (congrArg numeral e)
  rintro h x ⟨i,a⟩ ⟨j,b⟩ e
  rw [a,b,add_at,show ∀ k, INR •ₐ numeral k = numeral (k+1) from succ_at] at e
  have := num_inj e
  rw [a]
  exact h i (by omega)

/-- A closed induction sequent. Its free environment is the arbitrary
predicate program. No model or numeral decoding witness is an input. -/
theorem strong :
    Z2SEQ (ZALL •ₐ (ZIMP •ₐ (ZPUSH •ₐ (numeric ○ ZHD) •ₐ (ZALL •ₐ smaller)) •ₐ
      (INR ○ SUBS(ZTL, ZHD))))
      (ZALL •ₐ (ZIMP •ₐ (numeric ○ ZHD) •ₐ (INR ○ SUBS(ZTL, ZHD)))) := by
  rw [zpush_apply]
  have a := form_pull numeric_form ZHD
  have b := z2_form_inr SUBS(ZTL, ZHD)
  have c := form_push_iff.mpr ⟨a,form_all smaller_form⟩
  refine ⟨form_all (form_imp c b),form_all (form_imp a b),fun f h => ?_⟩
  rw [holds_all (form_imp c b)] at h
  rw [holds_all (form_imp a b)]
  simp only [holds_imp c b,holds_imp a b,holds_push,holds_zero,holds_dot numeric,numeric_iff,
    subs_apply,hd,tl] at h ⊢
  rintro _ ⟨n,rfl⟩
  induction n using Nat.strong_induction_on with
  | h n ih => exact h _ ⟨⟨n,rfl⟩,(smaller_iff f n).mpr ih⟩

theorem above {a : Completion} (h : Separated a) : ¬ TOP ≤ a := h.1
theorem below {a : Completion} (h : Separated a) : ¬ a ≤ BOT := h.2
theorem active {a : Completion} (h : Separated (a •ₐ BOT)) : a •ₐ BOT ≠ BOT :=
  fun e => h.2 (le_of_eq e)

abbrev lower := BOT
abbrev upper := TOP

/-- Match the printed facts after introducing their variables. Keep both large
sentences folded during dispatch. -/
macro "verifyHOLFact" : tactic => `(tactic| with_reducible first
  | exact congruence
  | exact holmodel_valid
  | exact state_closed
  | exact output _ _
  | exact machine_def
  | exact ziff_def
  | exact zguard_def
  | exact sentence_def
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
  | exact ziff_det
  | exact zguard_det
  | exact four_seq
  | exact table_pair _
  | exact strong
  | exact numeric_zero
  | exact numeric_succ
  | exact numeric_add
  | exact numeric_mul
  | exact above (iff_boundary lower lower lower).before.before.before
  | exact below (iff_boundary lower lower lower).before.before.before
  | exact active (iff_boundary lower lower lower).before.before
  | exact above (iff_boundary _ lower lower).before.before
  | exact below (iff_boundary _ lower lower).before.before
  | exact active (iff_boundary _ lower lower).before
  | exact above (iff_boundary _ _ lower).before
  | exact below (iff_boundary _ _ lower).before
  | exact active (iff_boundary _ _ lower)
  | exact above (iff_boundary _ _ upper)
  | exact below (iff_boundary _ _ lower)
  | exact above (guard_data lower lower lower).before.before.before
  | exact below (guard_data lower lower lower).before.before.before
  | exact active (guard_data lower lower lower).before.before
  | exact above (guard_data _ lower lower).before.before
  | exact below (guard_data _ lower lower).before.before
  | exact active (guard_data _ lower lower).before
  | exact above (guard_data _ _ lower).before
  | exact below (guard_data _ _ lower).before
  | exact active (guard_data _ _ lower)
  | exact above (guard_data _ _ upper)
  | exact below (guard_data _ _ lower)
  | exact levels_valid)

/-- Match the conditional rows after introducing their hypotheses. -/
macro "verifyHOLImpl" : tactic => `(tactic| with_reducible first
  | apply state_local <;> assumption
  | apply state_self <;> assumption
  | apply reflect_order <;> assumption
  | apply substitution <;> assumption
  | apply retract_le <;> assumption
  | apply range_fixed <;> assumption
  | apply range_project <;> assumption
  | apply range_seq <;> assumption
  | apply fixed_cast <;> assumption
  | apply table_intro <;> assumption
  | apply table_four <;> assumption
  | exact state_free _ _
  | apply zero_sequent <;> assumption)

end Hstar.Pomagma.CompletedHOL
