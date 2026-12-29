module

public import Hstar.Oracle.ShallowLogic
public import Hstar.Pomagma.GenericTypes
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ShallowAlgebra
import Hstar.Oracle.KernelOrder
import Hstar.Pomagma.Types
import Hstar.CombinatorEquations

/-! # Source-theory bridge for the shallow Z2 arithmetic calculus

Exposes the pure combinators, logical abbreviations, and `Z2VALID` predicate
used by `z2.theory`, proves every definitional equation and inference rule in
`Hstar.Observation.Completion`, and checks exact correspondence with
`Shallow.Basis.concrete`, `Shallow.Basis.Closed`, `PairOrder`, `WellFormedInv`,
and `Compressed`.
-/

public noncomputable section

namespace Hstar.Pomagma.CompletedZ2

open Hstar Hstar.Observation Hstar.ClosedLambda
open Hstar.Observation.Completion
open Hstar.Observation.Completion.Shallow

local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity : Behavior)
local notation "K" => embed (Algebra.denote Term.k : Behavior)
local notation "F" => embed Behavior.falseSelector
local notation "B" => embed (Algebra.denote Term.b : Behavior)
local notation "C" => embed (Algebra.denote Term.c : Behavior)
local notation "S" => embed (Algebra.denote Term.s : Behavior)
local notation "J" => embed (Algebra.denote Term.j : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "P" => embed (Algebra.denote Term.intersection : Behavior)
local notation "MU" => embed (Algebra.denote Term.closureFixedPoint : Behavior)
local notation "CI" => embed (Algebra.denote Term.box : Behavior)
local notation "PAIR" => embed (Algebra.denote Term.pair : Behavior)
local notation "INR" => embed (Algebra.denote Term.inr : Behavior)
local notation "DIV" => embed Behavior.div
local notation "SEMI" => embed Behavior.rawSemi
local notation "A" => embed Behavior.aConstructor
local notation "G0" => embed GenericTypes.genStep0
local notation "G1" => embed GenericTypes.genStep1
local notation "CB" => embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))
local notation "SUBS(" f ", " g ")" => app (app S f) g
local notation "TRAN(" f ", " g ")" => app (app C f) g

/-! ## Pure combinator constants and unary validity predicate -/

def Z2VALID (φ : Completion) : Prop := Basis.Valid φ

def Z2UNC : Completion := embed Cut.OpenModel.abstractBody
def Z2SSUCC : Completion := embed PartrecCompiler.strictSucc
def Z2REC : Completion := embed PartrecCompiler.recC
def Z2ADD : Completion := embed PartrecCompiler.addC
def Z2MUL : Completion := embed PartrecCompiler.mulC
def Z2MAYBE : Completion := embed Behavior.maybeCast
def Z2NUM : Completion := embed TestingLogic.Testable.natType
def Z2NATTEST : Completion := embed TestingLogic.Testable.natTest
def Z2NATGUARD : Completion := embed Completion.natGuard

def Z2HD : Completion := app CI K
def Z2TL : Completion := app CI F
def Z2FLS : Completion := comp K SUBS(comp PAIR (app K TOP), app K BOT)
def Z2NEG : Completion := comp TRAN(S, Z2FLS) (app B PAIR)
def Z2ALL : Completion := comp (app B (comp K K)) Z2UNC
def Z2CONJ : Completion :=
  comp (app B Z2NEG) (comp (app CB Z2NEG) (comp S (app B PAIR)))
def Z2EQ : Completion :=
  app (app Z2CONJ (comp K SUBS(comp PAIR Z2HD, Z2TL)))
    (comp K SUBS(comp PAIR Z2TL, Z2HD))
def Z2EQP : Completion := comp K SUBS(comp PAIR I, SUBS(comp PAIR Z2TL, Z2HD))
def Z2ISNUM : Completion :=
  app (app Z2CONJ (comp K SUBS(comp PAIR Z2NUM, I)))
    (comp Z2EQ SUBS(comp PAIR Z2NATTEST, app K I))
def Z2ISNUMP : Completion :=
  comp K SUBS(comp PAIR SUBS(comp PAIR Z2NUM, SUBS(comp PAIR Z2NATTEST, app K I)),
    SUBS(comp PAIR I, SUBS(comp PAIR (app K I), Z2NATTEST)))
def Z2ALLN : Completion := comp Z2ALL (app S (comp PAIR (comp Z2ISNUM Z2HD)))
def Z2ALLNP : Completion := comp Z2ALL (app S (comp PAIR (comp Z2ISNUMP Z2HD)))
def Z2EXISTS : Completion := comp Z2NEG (comp Z2ALL Z2NEG)

/-! ## Private helpers linking Z2 constants to `Shallow.Basis.concrete` -/

private theorem b_apply (f g x : Completion) : app (app (app B f) g) x = app f (app g x) :=
  Completion.comp_apply f g x

private theorem cb_apply (f g x : Completion) : app (app (app CB f) g) x = app g (app f x) := by
  approximate_completion
  rw [Behavior.cb_app, Behavior.comp_apply]

private theorem comp_embed (a b : Behavior) :
    comp (embed a) (embed b) = embed (Algebra.comp a b) := by
  change app (app B (embed a)) (embed b) = embed (Algebra.comp a b)
  rw [app_embed, app_embed]
  rfl

private theorem comp_id_right (x : Completion) : comp x I = x :=
  Basis.concrete.right x

private theorem z2hd_eq : Z2HD = Basis.concrete.hd := by
  apply ext_app; intro x
  simp only [Z2HD, Basis.hd, Basis.concrete, Completion.tran_apply, Completion.identity_apply]
  approximate_completion
  exact Behavior.box_apply _ _

private theorem z2tl_eq : Z2TL = Basis.concrete.tl := by
  apply ext_app; intro x
  simp only [Z2TL, Basis.tl, Basis.concrete, Completion.tran_apply, Completion.identity_apply]
  approximate_completion
  change Behavior.app (Behavior.box Behavior.falseSelector) _ = _
  rw [Behavior.box_apply]
  rfl

private theorem z2fls_eq : Z2FLS = Basis.concrete.fls := rfl

private theorem z2neg_app (a : Completion) :
    app Z2NEG a = Basis.concrete.neg a := by
  apply ext_app; intro e
  simp only [Z2NEG, Basis.neg, Basis.imp, Basis.push, Basis.concrete,
    Completion.comp_apply, Completion.tran_apply, Completion.subs_apply, z2fls_eq]
  rw [b_apply]

private theorem z2all_app (a : Completion) :
    app Z2ALL a = Basis.concrete.all a := by
  apply ext_app; intro e
  simp only [Z2ALL, Z2UNC, Basis.all, Basis.concrete, Completion.comp_apply, b_apply]

private theorem z2conj_app (a b : Completion) :
    app (app Z2CONJ a) b = Basis.concrete.conj a b := by
  rw [Z2CONJ, Completion.comp_apply, b_apply, Completion.comp_apply,
    Completion.comp_apply, cb_apply]
  have h1 : app (app B PAIR) a = comp PAIR a := rfl
  rw [h1, z2neg_app, z2neg_app]
  rfl

private theorem z2eq_eq : Z2EQ = Basis.concrete.eq Basis.concrete.hd Basis.concrete.tl := by
  rw [Z2EQ, z2conj_app, z2hd_eq, z2tl_eq]
  rfl

private theorem z2eq_comp_push (a c : Completion) :
    comp Z2EQ SUBS(comp PAIR a, c) = Basis.concrete.eq a c := by
  rw [z2eq_eq]
  change Basis.concrete.dot (Basis.concrete.eq Basis.concrete.hd Basis.concrete.tl)
    (Basis.concrete.push a c) = Basis.concrete.eq a c
  rw [Basis.eq_dot, Basis.hd_push, Basis.tl_push]

private theorem z2eq_comp (w : Completion) :
    comp Z2EQ w = Basis.concrete.eq (comp Basis.concrete.hd w) (comp Basis.concrete.tl w) := by
  rw [z2eq_eq]
  exact Basis.eq_dot Basis.concrete _ _ _

private theorem z2eqp_comp_push (a c : Completion) :
    comp Z2EQP SUBS(comp PAIR a, c) = Basis.concrete.eqP a c := by
  change Basis.concrete.dot (Basis.concrete.atom Basis.concrete.i
    (Basis.concrete.push Z2TL Z2HD)) (Basis.concrete.push a c) = Basis.concrete.eqP a c
  rw [z2hd_eq, z2tl_eq, Basis.atom_dot, Basis.concrete.left, Basis.push_dot,
    Basis.tl_push, Basis.hd_push]
  rfl

private theorem z2isnum_eq : Z2ISNUM = Basis.concrete.isNum Basis.concrete.i := by
  rw [Z2ISNUM, z2conj_app, z2eq_comp_push]
  change Basis.concrete.conj (Basis.concrete.atom Z2NUM I)
    (Basis.concrete.eq Z2NATTEST (app K I)) =
    Basis.concrete.conj (Basis.concrete.atom (comp Z2NUM I) I)
      (Basis.concrete.eq (comp Z2NATTEST I) (app K I))
  rw [comp_id_right, comp_id_right]

private theorem z2isnum_comp (a : Completion) :
    comp Z2ISNUM a = Basis.concrete.isNum a := by
  rw [z2isnum_eq]
  change Basis.concrete.dot (Basis.concrete.isNum Basis.concrete.i) a = _
  rw [Basis.isNum_dot, Basis.concrete.left]

private theorem z2isnump_eq : Z2ISNUMP = Basis.concrete.isNumP Basis.concrete.i := by
  change Basis.concrete.atom
    (Basis.concrete.push Z2NUM (Basis.concrete.push Z2NATTEST (app K I)))
    (Basis.concrete.push I (Basis.concrete.push (app K I) Z2NATTEST)) =
    Basis.concrete.atom
      (Basis.concrete.push (comp Z2NUM I) (Basis.concrete.push (comp Z2NATTEST I) (app K I)))
      (Basis.concrete.push I (Basis.concrete.push (app K I) (comp Z2NATTEST I)))
  rw [comp_id_right, comp_id_right]

private theorem z2isnump_comp (a : Completion) :
    comp Z2ISNUMP a = Basis.concrete.isNumP a := by
  rw [z2isnump_eq]
  change Basis.concrete.dot (Basis.concrete.isNumP Basis.concrete.i) a = _
  rw [Basis.isNumP_dot, Basis.concrete.left]

private theorem z2alln_app (a : Completion) :
    app Z2ALLN a = Basis.concrete.allN a := by
  rw [Z2ALLN, Completion.comp_apply, z2all_app, z2isnum_comp, z2hd_eq]
  rfl

private theorem z2allnp_app (a : Completion) :
    app Z2ALLNP a = Basis.concrete.allNP a := by
  rw [Z2ALLNP, Completion.comp_apply, z2all_app, z2isnump_comp, z2hd_eq]
  rfl

private theorem z2exists_app (a : Completion) :
    app Z2EXISTS a = Basis.concrete.existsS a := by
  rw [Z2EXISTS, Completion.comp_apply, Completion.comp_apply, z2neg_app, z2all_app, z2neg_app]
  rfl

/-! ## Definitional equations for Z2 combinators (checked in `Completion`) -/

theorem z2unc_def : Z2UNC = comp (app CB (app C PAIR)) B := by
  apply ext_app; intro p; apply ext_app; intro e; apply ext_app; intro x
  rw [Completion.comp_apply, cb_apply, b_apply, Completion.tran_apply]
  exact Cut.OpenModel.body_at p e x

theorem z2ssucc_def : Z2SSUCC = SUBS(SUBS(I, INR), comp K INR) := by
  rw [Z2SSUCC]
  apply ext_app; intro m
  simp only [Completion.subs_apply, Completion.identity_apply, Completion.comp_apply]
  approximate_completion
  exact PartrecCompiler.strictSucc_apply _

theorem z2rec_def :
    Z2REC = comp (app B Y) (comp (app CB S) (comp B (comp C (app C I)))) := by
  rw [Z2REC]
  apply ext_app; intro z; apply ext_app; intro s
  rw [Completion.comp_apply, b_apply, Completion.comp_apply, cb_apply, Completion.comp_apply]
  approximate_completion
  apply Behavior.ext; intro n
  rw [PartrecCompiler.recC_apply]
  rw [Behavior.leastFixedPoint_apply]
  congr 1; apply congrArg Behavior.fixed
  apply Behavior.ext; intro r; apply Behavior.ext; intro m
  simp only [Behavior.comp_apply, Behavior.b_eval, Behavior.tran_apply, Behavior.identity_apply]
  unfold PartrecCompiler.recStep
  beta
  congr 1
  apply Behavior.ext; intro u
  change Behavior.app (Behavior.app (Behavior.app PartrecCompiler.recK _) _) u = _
  unfold PartrecCompiler.recK
  beta
  exact (Behavior.subs_apply _ _ _).symm

theorem z2add_def : Z2ADD = app C TRAN(Z2REC, app K Z2SSUCC) := by
  rw [Z2ADD, Z2REC, Z2SSUCC]
  apply ext_app; intro a; apply ext_app; intro b
  rw [Completion.tran_apply, Completion.tran_apply]
  approximate_completion
  unfold PartrecCompiler.addC
  beta

theorem z2mul_def : Z2MUL = app C (comp (app Z2REC K) (comp K Z2ADD)) := by
  rw [Z2MUL, Z2REC, Z2ADD]
  apply ext_app; intro a; apply ext_app; intro b
  rw [Completion.tran_apply, Completion.comp_apply, Completion.comp_apply]
  approximate_completion
  unfold PartrecCompiler.mulC
  beta

theorem z2maybe_def :
    Z2MAYBE = app (app P (app A (app G0 (app G1 K))))
      SUBS(SUBS(I, TRAN(TRAN(I, K), TOP)),
        comp (app CB (comp (app B INR) J)) TRAN(I, TOP)) := by
  rw [Z2MAYBE]
  have hraw : Behavior.app Behavior.aConstructor (Behavior.app GenericTypes.genStep0
      (Behavior.app GenericTypes.genStep1 (Algebra.denote .k))) = Behavior.rawMaaybe := by
    change Behavior.app Behavior.aConstructor _ =
      Behavior.app Behavior.aConstructor (Algebra.denote .maaybeTransport)
    congr 1
    apply Behavior.ext; intro r; apply Behavior.ext; intro s
    apply Behavior.ext; intro f; apply Behavior.ext; intro x; apply Behavior.ext; intro y
    change Behavior.app (Behavior.app (Behavior.app
      (Hereditary.inst (Behavior.app GenericTypes.genStep0
        (Behavior.app GenericTypes.genStep1 (Algebra.denote .k))) r s) f) x) y =
      Behavior.app (Behavior.app (Behavior.app (Behavior.maaybeTransport r s) f) x) y
    simp only [GenericTypes.genStep0, GenericTypes.genStep1, GenericTypes.generatorArrow_apply,
      TypeConstruction.arrow_apply, Hereditary.inst,
      Behavior.falseSelector_apply, Behavior.k_apply, Behavior.maaybeTransport_apply]
    rfl
  simp only [app_embed, comp_embed, hraw]
  exact congrArg embed Behavior.maybeCast_eq_p

theorem z2num_def :
    Z2NUM = app MU (comp (app P Z2MAYBE) (comp (app C TRAN(I, K)) (app B INR))) := by
  rw [Z2NUM, Z2MAYBE]
  simp only [app_embed, comp_embed]
  apply congrArg embed
  rw [TestingLogic.Testable.natType, TestingLogic.Testable.natTypeStep]
  rw [TypeConstruction.closureFixedPoint_apply]
  congr 1; apply congrArg (Algebra.comp (Behavior.app (Algebra.denote .intersection) Behavior.maybeCast))
  apply Behavior.ext; intro a; apply Behavior.ext; intro x
  change Behavior.app (TestingLogic.Testable.maybeMap a) x = _
  rw [TestingLogic.Testable.maybeMap_apply]
  simp only [Behavior.comp_apply, Behavior.tran_apply, Behavior.identity_apply]
  rfl

theorem z2nattest_def :
    Z2NATTEST = app Y (comp (app B SEMI) (app C TRAN(I, I))) := by
  rw [Z2NATTEST]
  simp only [app_embed, comp_embed]
  apply congrArg embed
  rw [TestingLogic.Testable.natTest, Behavior.leastFixedPoint_apply]
  apply congrArg Behavior.fixed
  apply Behavior.ext; intro r; apply Behavior.ext; intro x
  rw [TestingLogic.Testable.natTestStep_apply]
  simp only [Behavior.comp_apply, Behavior.b_eval, Behavior.tran_apply, Behavior.identity_apply]

theorem z2natguard_def :
    Z2NATGUARD = comp (app S (comp Z2NATTEST Z2NUM)) (app CB Z2NUM) := by
  rw [Z2NATGUARD, Z2NATTEST, Z2NUM]
  apply ext_app; intro f; apply ext_app; intro x
  rw [Completion.comp_apply, Completion.subs_apply, cb_apply, Completion.comp_apply]
  approximate_completion
  unfold Completion.natGuard SystemF.Certificate.test
  beta
  simp only [Fin.cases_zero]
  exact congrArg (fun u => Behavior.app u _) (Behavior.comp_apply _ _ _)

theorem z2hd_def : Z2HD = app CI K := by rfl
theorem z2tl_def : Z2TL = app CI F := by rfl
theorem z2fls_def : Z2FLS = comp K SUBS(comp PAIR (app K TOP), app K BOT) := by rfl
theorem z2neg_def : Z2NEG = comp TRAN(S, Z2FLS) (app B PAIR) := by rfl
theorem z2all_def : Z2ALL = comp (app B (comp K K)) Z2UNC := by rfl
theorem z2conj_def :
    Z2CONJ = comp (app B Z2NEG) (comp (app CB Z2NEG) (comp S (app B PAIR))) := by rfl
theorem z2eq_def :
    Z2EQ = app (app Z2CONJ (comp K SUBS(comp PAIR Z2HD, Z2TL)))
      (comp K SUBS(comp PAIR Z2TL, Z2HD)) := by rfl
theorem z2eqp_def : Z2EQP = comp K SUBS(comp PAIR I, SUBS(comp PAIR Z2TL, Z2HD)) := by rfl
theorem z2isnum_def :
    Z2ISNUM = app (app Z2CONJ (comp K SUBS(comp PAIR Z2NUM, I)))
      (comp Z2EQ SUBS(comp PAIR Z2NATTEST, app K I)) := by rfl
theorem z2isnump_def :
    Z2ISNUMP = comp K SUBS(comp PAIR SUBS(comp PAIR Z2NUM, SUBS(comp PAIR Z2NATTEST, app K I)),
      SUBS(comp PAIR I, SUBS(comp PAIR (app K I), Z2NATTEST))) := by rfl
theorem z2alln_def : Z2ALLN = comp Z2ALL (app S (comp PAIR (comp Z2ISNUM Z2HD))) := by rfl
theorem z2allnp_def : Z2ALLNP = comp Z2ALL (app S (comp PAIR (comp Z2ISNUMP Z2HD))) := by rfl
theorem z2exists_def : Z2EXISTS = comp Z2NEG (comp Z2ALL Z2NEG) := by rfl

/-! ## Basis equations and abbreviation unfolding laws -/

theorem z2_fst (x y : Completion) : comp Z2HD SUBS(comp PAIR x, y) = x := by
  rw [z2hd_eq]; exact Basis.concrete.hd_push x y

theorem z2_snd (x y : Completion) : comp Z2TL SUBS(comp PAIR x, y) = y := by
  rw [z2tl_eq]; exact Basis.concrete.tl_push x y

theorem z2_under (x y : Completion) :
    comp (app Z2UNC x) y = app Z2UNC (comp x SUBS(comp PAIR Z2HD, comp y Z2TL)) := by
  rw [z2hd_eq, z2tl_eq]; exact Basis.concrete.under x y

theorem z2_neg_apply (a : Completion) : app Z2NEG a = SUBS(comp PAIR a, Z2FLS) :=
  z2neg_app a

theorem z2_all_apply (a : Completion) : app Z2ALL a = comp K (comp K (app Z2UNC a)) :=
  z2all_app a

theorem z2_conj_apply (a b : Completion) :
    app (app Z2CONJ a) b = app Z2NEG SUBS(comp PAIR a, app Z2NEG b) := by
  rw [z2conj_app, z2neg_app, z2neg_app]; rfl

theorem z2_alln_apply (a : Completion) :
    app Z2ALLN a = app Z2ALL SUBS(comp PAIR (comp Z2ISNUM Z2HD), a) := by
  rw [Z2ALLN, Completion.comp_apply]

theorem z2_allnp_apply (a : Completion) :
    app Z2ALLNP a = app Z2ALL SUBS(comp PAIR (comp Z2ISNUMP Z2HD), a) := by
  rw [Z2ALLNP, Completion.comp_apply]

theorem z2_exists_apply (a : Completion) :
    app Z2EXISTS a = app Z2NEG (app Z2ALL (app Z2NEG a)) := by
  rw [Z2EXISTS, Completion.comp_apply, Completion.comp_apply]

theorem z2_neg_dot (a s : Completion) : comp (app Z2NEG a) s = app Z2NEG (comp a s) := by
  rw [z2neg_app, z2neg_app]; exact Basis.neg_dot Basis.concrete a s

theorem z2_all_dot (a s : Completion) :
    comp (app Z2ALL a) s = app Z2ALL (comp a SUBS(comp PAIR Z2HD, comp s Z2TL)) := by
  rw [z2all_app, z2all_app, z2hd_eq, z2tl_eq]; exact Basis.all_dot Basis.concrete a s

theorem z2_alln_dot (a s : Completion) :
    comp (app Z2ALLN a) s = app Z2ALLN (comp a SUBS(comp PAIR Z2HD, comp s Z2TL)) := by
  rw [z2alln_app, z2alln_app, z2hd_eq, z2tl_eq]; exact Basis.allN_dot Basis.concrete a s

theorem z2_allnp_dot (a s : Completion) :
    comp (app Z2ALLNP a) s = app Z2ALLNP (comp a SUBS(comp PAIR Z2HD, comp s Z2TL)) := by
  rw [z2allnp_app, z2allnp_app, z2hd_eq, z2tl_eq]; exact Basis.allNP_dot Basis.concrete a s

theorem z2_exists_dot (a s : Completion) :
    comp (app Z2EXISTS a) s = app Z2EXISTS (comp a SUBS(comp PAIR Z2HD, comp s Z2TL)) := by
  rw [z2exists_app, z2exists_app, z2hd_eq, z2tl_eq]; exact Basis.existsS_dot Basis.concrete a s

/-! ## Bidirectional program bridges -/

theorem z2_order_in {p q : Completion} (h : p ≤ q) :
    Z2VALID (comp K SUBS(comp PAIR p, q)) :=
  Basis.checked.order_in p q h

theorem z2_order_out {p q : Completion} (h : Z2VALID (comp K SUBS(comp PAIR p, q))) :
    p ≤ q :=
  Basis.checked.order_out p q h

theorem z2_nat_in {p q : Completion} (h : app Z2NATGUARD p ≤ app Z2NATGUARD q) :
    Z2VALID (app Z2ALLN (comp K SUBS(comp PAIR (comp p Z2HD), comp q Z2HD))) := by
  rw [Z2VALID, z2alln_app, z2hd_eq]
  exact Basis.checked.nat_in p q h

theorem z2_nat_out {p q : Completion}
    (h : Z2VALID (app Z2ALLN (comp K SUBS(comp PAIR (comp p Z2HD), comp q Z2HD)))) :
    app Z2NATGUARD p ≤ app Z2NATGUARD q := by
  rw [Z2VALID, z2alln_app, z2hd_eq] at h
  exact Basis.checked.nat_out p q h

private theorem compressed_checked : Basis.concrete.Compressed Basis.Valid :=
  Basis.Compressed.ofClosed Basis.checked pairOrder_checked wellFormedInv_checked

theorem z2_nat_in_p {p q : Completion} (h : app Z2NATGUARD p ≤ app Z2NATGUARD q) :
    Z2VALID (app Z2ALLNP (comp K SUBS(comp PAIR (comp p Z2HD), comp q Z2HD))) := by
  rw [Z2VALID, z2allnp_app, z2hd_eq]
  exact compressed_checked.nat_in_p p q h

theorem z2_nat_out_p {p q : Completion}
    (h : Z2VALID (app Z2ALLNP (comp K SUBS(comp PAIR (comp p Z2HD), comp q Z2HD)))) :
    app Z2NATGUARD p ≤ app Z2NATGUARD q := by
  rw [Z2VALID, z2allnp_app, z2hd_eq] at h
  exact compressed_checked.nat_out_p p q h

theorem z2_div_in {p q : Completion} (h : q ≤ comp DIV p) :
    Z2VALID SUBS(comp PAIR (comp K SUBS(comp PAIR p, app K BOT)),
      comp K SUBS(comp PAIR q, app K BOT)) := by
  have hcons := (Kernel.consequence p q).mp h
  intro e
  refine ⟨app p e ≤ BOT → app q e ≤ BOT, ?_, fun hp =>
    (hcons e (le_antisymm hp (embed_bot_le _))).le⟩
  change Basis.Decodes (app (Basis.concrete.imp (Basis.concrete.atom p (app K BOT))
    (Basis.concrete.atom q (app K BOT))) e) _
  rw [Basis.imp_at, Basis.atom_at, Basis.atom_at, Completion.k_apply]
  exact .imp (.atom _ _) (.atom _ _)

theorem z2_div_out {p q : Completion}
    (h : Z2VALID SUBS(comp PAIR (comp K SUBS(comp PAIR p, app K BOT)),
      comp K SUBS(comp PAIR q, app K BOT))) :
    q ≤ comp DIV p := by
  rw [Kernel.consequence]
  intro e hpe
  obtain ⟨Prop_, hP, hp⟩ := h e
  have hd : Basis.Decodes (app (Basis.concrete.imp (Basis.concrete.atom p (app K BOT))
      (Basis.concrete.atom q (app K BOT))) e) (app p e ≤ BOT → app q e ≤ BOT) := by
    rw [Basis.imp_at, Basis.atom_at, Basis.atom_at, Completion.k_apply]
    exact .imp (.atom _ _) (.atom _ _)
  have himp := (Basis.Decodes.unique hd hP) ▸ hp
  exact le_antisymm (himp hpe.le) (embed_bot_le _)

theorem z2_eqp_in (a : Completion) :
    Z2VALID (comp Z2EQP SUBS(comp PAIR a, a)) := by
  rw [Z2VALID, z2eqp_comp_push]
  exact (valid_eqP_iff a a).mpr rfl

theorem z2_eqp_out {a c : Completion} (h : Z2VALID (comp Z2EQP SUBS(comp PAIR a, c))) :
    a = c := by
  rw [Z2VALID, z2eqp_comp_push] at h
  exact (valid_eqP_iff a c).mp h

/-! ## Formation, well-formedness inversion, and substitution -/

theorem z2_form_atom (p q : Completion) :
    Z2VALID SUBS(comp PAIR (comp K SUBS(comp PAIR p, q)),
      comp K SUBS(comp PAIR p, q)) :=
  Basis.checked.form_atom p q

theorem z2_form_imp {a b : Completion}
    (ha : Z2VALID SUBS(comp PAIR a, a)) (hb : Z2VALID SUBS(comp PAIR b, b)) :
    Z2VALID SUBS(comp PAIR SUBS(comp PAIR a, b), SUBS(comp PAIR a, b)) :=
  Basis.checked.form_imp a b ha hb

theorem z2_form_all {a : Completion} (ha : Z2VALID SUBS(comp PAIR a, a)) :
    Z2VALID SUBS(comp PAIR (app Z2ALL a), app Z2ALL a) := by
  rw [Z2VALID, z2all_app]; exact Basis.checked.form_all a ha

theorem z2_form_allnp {a : Completion} (ha : Z2VALID SUBS(comp PAIR a, a)) :
    Z2VALID SUBS(comp PAIR (app Z2ALLNP a), app Z2ALLNP a) := by
  rw [Z2VALID, z2allnp_app]; exact compressed_checked.form_allNP a ha

theorem z2_form_of_valid {a : Completion} (ha : Z2VALID a) :
    Z2VALID SUBS(comp PAIR a, a) :=
  wellFormedInv_checked.form_of_valid a ha

theorem z2_form_imp_left {a b : Completion}
    (h : Z2VALID SUBS(comp PAIR SUBS(comp PAIR a, b), SUBS(comp PAIR a, b))) :
    Z2VALID SUBS(comp PAIR a, a) :=
  wellFormedInv_checked.form_imp_left a b h

theorem z2_form_imp_right {a b : Completion}
    (h : Z2VALID SUBS(comp PAIR SUBS(comp PAIR a, b), SUBS(comp PAIR a, b))) :
    Z2VALID SUBS(comp PAIR b, b) :=
  wellFormedInv_checked.form_imp_right a b h

theorem z2_sub {a : Completion} (s : Completion) (ha : Z2VALID a) :
    Z2VALID (comp a s) :=
  Basis.checked.sub a s ha

/-! ## Classical propositional logic, quantifiers, Leibniz, comprehension -/

theorem z2_mp {a b : Completion} (ha : Z2VALID a) (hab : Z2VALID SUBS(comp PAIR a, b)) :
    Z2VALID b :=
  Basis.checked.mp a b ha hab

theorem z2_k_ax {a b : Completion}
    (ha : Z2VALID SUBS(comp PAIR a, a)) (hb : Z2VALID SUBS(comp PAIR b, b)) :
    Z2VALID SUBS(comp PAIR a, SUBS(comp PAIR b, a)) :=
  Basis.checked.k_ax a b ha hb

theorem z2_s_ax {a w : Completion}
    (ha : Z2VALID SUBS(comp PAIR a, a))
    (h1 : Z2VALID SUBS(comp PAIR (comp Z2HD w), comp Z2HD w))
    (h2 : Z2VALID SUBS(comp PAIR (comp Z2TL w), comp Z2TL w)) :
    Z2VALID SUBS(comp PAIR SUBS(comp PAIR a, SUBS(comp PAIR (comp Z2HD w), comp Z2TL w)),
      SUBS(comp PAIR SUBS(comp PAIR a, comp Z2HD w), SUBS(comp PAIR a, comp Z2TL w))) := by
  rw [z2hd_eq] at h1 ⊢
  rw [z2tl_eq] at h2 ⊢
  exact Basis.checked.s_ax a w ha h1 h2

theorem z2_dne {a : Completion} (ha : Z2VALID SUBS(comp PAIR a, a)) :
    Z2VALID SUBS(comp PAIR (app Z2NEG (app Z2NEG a)), a) := by
  rw [Z2VALID, z2neg_app, z2neg_app]; exact Basis.checked.dne a ha

theorem z2_gen {a : Completion} (ha : Z2VALID a) : Z2VALID (app Z2ALL a) := by
  rw [Z2VALID, z2all_app]; exact Basis.checked.gen a ha

theorem z2_inst {a : Completion} (t : Completion) (ha : Z2VALID SUBS(comp PAIR a, a)) :
    Z2VALID SUBS(comp PAIR (app Z2ALL a), comp a SUBS(comp PAIR t, I)) := by
  rw [Z2VALID, z2all_app]; exact Basis.checked.inst a t ha

theorem z2_vac {a : Completion} (ha : Z2VALID SUBS(comp PAIR a, a)) :
    Z2VALID SUBS(comp PAIR a, app Z2ALL (comp a Z2TL)) := by
  rw [Z2VALID, z2all_app, z2tl_eq]; exact Basis.checked.vac a ha

theorem z2_dist_all {a b : Completion}
    (ha : Z2VALID SUBS(comp PAIR a, a)) (hb : Z2VALID SUBS(comp PAIR b, b)) :
    Z2VALID SUBS(comp PAIR (app Z2ALL SUBS(comp PAIR a, b)),
      SUBS(comp PAIR (app Z2ALL a), app Z2ALL b)) := by
  rw [Z2VALID, z2all_app, z2all_app, z2all_app]
  exact Basis.checked.dist_all a b ha hb

theorem z2_leibniz {a : Completion} (w : Completion) (ha : Z2VALID SUBS(comp PAIR a, a)) :
    Z2VALID SUBS(comp PAIR (comp Z2EQ w),
      SUBS(comp PAIR (comp a SUBS(comp PAIR (comp Z2HD w), I)),
        comp a SUBS(comp PAIR (comp Z2TL w), I))) := by
  rw [Z2VALID, z2eq_comp, z2hd_eq, z2tl_eq]
  exact Basis.checked.leibniz a w ha

theorem z2_comprehension {a : Completion} (ha : Z2VALID SUBS(comp PAIR a, a)) :
    Z2VALID (app Z2EXISTS (app Z2ALLN (app (app Z2CONJ
      SUBS(comp PAIR (comp K SUBS(comp PAIR SUBS(comp Z2HD Z2TL, Z2HD), app K BOT)),
        comp a SUBS(comp PAIR Z2HD, comp Z2TL Z2TL)))
      SUBS(comp PAIR (comp a SUBS(comp PAIR Z2HD, comp Z2TL Z2TL)),
        comp K SUBS(comp PAIR SUBS(comp Z2HD Z2TL, Z2HD), app K BOT))))) := by
  rw [Z2VALID, z2exists_app, z2alln_app, z2conj_app, z2hd_eq, z2tl_eq]
  exact Basis.checked.comprehension a ha

/-! ## Eleven closed second-order arithmetic axioms -/

theorem z2_set_induct :
    Z2VALID (app Z2ALL SUBS(comp PAIR
      (comp K SUBS(comp PAIR SUBS(Z2HD, app K K), app K BOT)),
      SUBS(comp PAIR
        (app Z2ALLN SUBS(comp PAIR
          (comp K SUBS(comp PAIR SUBS(comp Z2HD Z2TL, Z2HD), app K BOT)),
          comp K SUBS(comp PAIR SUBS(comp Z2HD Z2TL, comp INR Z2HD), app K BOT))),
        app Z2ALLN (comp K SUBS(comp PAIR SUBS(comp Z2HD Z2TL, Z2HD), app K BOT))))) := by
  rw [Z2VALID, z2all_app, z2alln_app, z2alln_app, z2hd_eq, z2tl_eq]
  exact Basis.checked.set_induct

theorem z2_num_zero : Z2VALID (comp Z2ISNUM (app K K)) := by
  rw [Z2VALID, z2isnum_comp]; exact Basis.checked.num_zero

theorem z2_num_succ : Z2VALID (app Z2ALLN (comp Z2ISNUM (comp INR Z2HD))) := by
  rw [Z2VALID, z2alln_app, z2isnum_comp, z2hd_eq]; exact Basis.checked.num_succ

theorem z2_num_add :
    Z2VALID (app Z2ALLN (app Z2ALLN (comp Z2ISNUM SUBS(comp Z2ADD (comp Z2HD Z2TL), Z2HD)))) := by
  rw [Z2VALID, z2alln_app, z2alln_app, z2isnum_comp, z2hd_eq, z2tl_eq]
  exact Basis.checked.num_add

theorem z2_num_mul :
    Z2VALID (app Z2ALLN (app Z2ALLN (comp Z2ISNUM SUBS(comp Z2MUL (comp Z2HD Z2TL), Z2HD)))) := by
  rw [Z2VALID, z2alln_app, z2alln_app, z2isnum_comp, z2hd_eq, z2tl_eq]
  exact Basis.checked.num_mul

theorem z2_disjoint :
    Z2VALID (app Z2ALLN (app Z2NEG (comp Z2EQ SUBS(comp PAIR (comp INR Z2HD), app K K)))) := by
  rw [Z2VALID, z2alln_app, z2neg_app, z2eq_comp_push, z2hd_eq]
  exact Basis.checked.disjoint

theorem z2_injective :
    Z2VALID (app Z2ALLN (app Z2ALLN SUBS(comp PAIR
      (comp Z2EQ SUBS(comp PAIR (comp INR (comp Z2HD Z2TL)), comp INR Z2HD)),
      comp Z2EQ SUBS(comp PAIR (comp Z2HD Z2TL), Z2HD)))) := by
  rw [Z2VALID, z2alln_app, z2alln_app, z2eq_comp_push, z2eq_comp_push, z2hd_eq, z2tl_eq]
  exact Basis.checked.injective

theorem z2_add_zero :
    Z2VALID (app Z2ALLN (comp Z2EQ SUBS(comp PAIR SUBS(comp Z2ADD Z2HD, app K K), Z2HD))) := by
  rw [Z2VALID, z2alln_app, z2eq_comp_push, z2hd_eq]
  exact Basis.checked.add_zero

theorem z2_add_succ :
    Z2VALID (app Z2ALLN (app Z2ALLN (comp Z2EQ SUBS(comp PAIR
      SUBS(comp Z2ADD (comp Z2HD Z2TL), comp INR Z2HD),
      comp INR SUBS(comp Z2ADD (comp Z2HD Z2TL), Z2HD))))) := by
  rw [Z2VALID, z2alln_app, z2alln_app, z2eq_comp_push, z2hd_eq, z2tl_eq]
  exact Basis.checked.add_succ

theorem z2_mul_zero :
    Z2VALID (app Z2ALLN (comp Z2EQ SUBS(comp PAIR SUBS(comp Z2MUL Z2HD, app K K), app K K))) := by
  rw [Z2VALID, z2alln_app, z2eq_comp_push, z2hd_eq]
  exact Basis.checked.mul_zero

theorem z2_mul_succ :
    Z2VALID (app Z2ALLN (app Z2ALLN (comp Z2EQ SUBS(comp PAIR
      SUBS(comp Z2MUL (comp Z2HD Z2TL), comp INR Z2HD),
      SUBS(comp Z2ADD SUBS(comp Z2MUL (comp Z2HD Z2TL), Z2HD), comp Z2HD Z2TL))))) := by
  rw [Z2VALID, z2alln_app, z2alln_app, z2eq_comp_push, z2hd_eq, z2tl_eq]
  exact Basis.checked.mul_succ

/-! ## Pair-order laws and compressed positive shortcuts -/

theorem z2_atom_fst (p q : Completion) :
    Z2VALID SUBS(comp PAIR (comp K SUBS(comp PAIR p, q)),
      comp K SUBS(comp PAIR (comp Z2HD p), comp Z2HD q)) := by
  rw [Z2VALID, z2hd_eq]; exact pairOrder_checked.atom_fst p q

theorem z2_atom_snd (p q : Completion) :
    Z2VALID SUBS(comp PAIR (comp K SUBS(comp PAIR p, q)),
      comp K SUBS(comp PAIR (comp Z2TL p), comp Z2TL q)) := by
  rw [Z2VALID, z2tl_eq]; exact pairOrder_checked.atom_snd p q

theorem z2_atom_push (p q : Completion) :
    Z2VALID SUBS(comp PAIR (comp K SUBS(comp PAIR (comp Z2HD p), comp Z2HD q)),
      SUBS(comp PAIR (comp K SUBS(comp PAIR (comp Z2TL p), comp Z2TL q)),
        comp K SUBS(comp PAIR SUBS(comp PAIR (comp Z2HD p), comp Z2TL p),
          SUBS(comp PAIR (comp Z2HD q), comp Z2TL q)))) := by
  rw [Z2VALID, z2hd_eq, z2tl_eq]; exact pairOrder_checked.atom_push p q

theorem z2_imp_trans {a b c : Completion}
    (h1 : Z2VALID SUBS(comp PAIR a, b)) (h2 : Z2VALID SUBS(comp PAIR b, c)) :
    Z2VALID SUBS(comp PAIR a, c) :=
  compressed_checked.imp_trans a b c h1 h2

theorem z2_imp_swap {a b c : Completion}
    (h : Z2VALID SUBS(comp PAIR a, SUBS(comp PAIR b, c))) :
    Z2VALID SUBS(comp PAIR b, SUBS(comp PAIR a, c)) :=
  compressed_checked.imp_swap a b c h

theorem z2_imp_S {a b c : Completion}
    (h : Z2VALID SUBS(comp PAIR a, SUBS(comp PAIR b, c))) :
    Z2VALID SUBS(comp PAIR SUBS(comp PAIR a, b), SUBS(comp PAIR a, c)) :=
  compressed_checked.imp_S a b c h

theorem z2_weaken {g c : Completion}
    (hg : Z2VALID SUBS(comp PAIR g, g)) (hc : Z2VALID c) :
    Z2VALID SUBS(comp PAIR g, c) :=
  compressed_checked.weaken g c hg hc

theorem z2_imp_under {g a c : Completion}
    (hg : Z2VALID SUBS(comp PAIR g, g)) (h : Z2VALID SUBS(comp PAIR a, c)) :
    Z2VALID SUBS(comp PAIR SUBS(comp PAIR g, a), SUBS(comp PAIR g, c)) :=
  compressed_checked.imp_under g a c hg h

theorem z2_gen_allnp {a : Completion}
    (h : Z2VALID SUBS(comp PAIR (comp Z2ISNUMP Z2HD), a)) :
    Z2VALID (app Z2ALLNP a) := by
  rw [Z2VALID, z2allnp_app]; rw [Z2VALID, z2isnump_comp, z2hd_eq] at h
  exact compressed_checked.gen_allNP a h

theorem z2_ctx_gen_allnp {g a : Completion}
    (h : Z2VALID SUBS(comp PAIR (comp g Z2TL), SUBS(comp PAIR (comp Z2ISNUMP Z2HD), a))) :
    Z2VALID SUBS(comp PAIR g, app Z2ALLNP a) := by
  rw [Z2VALID, z2allnp_app]; rw [Z2VALID, z2tl_eq, z2isnump_comp, z2hd_eq] at h
  exact compressed_checked.ctx_gen_allNP g a h

theorem z2_allnp_inst {a : Completion} (t : Completion)
    (ha : Z2VALID SUBS(comp PAIR a, a)) (h : Z2VALID (app Z2ALLNP a)) :
    Z2VALID SUBS(comp PAIR (comp Z2ISNUMP t), comp a SUBS(comp PAIR t, I)) := by
  rw [Z2VALID, z2isnump_comp]; rw [Z2VALID, z2allnp_app] at h
  exact compressed_checked.allNP_inst a t ha h

theorem z2_allnp_inst_self {a : Completion} (t : Completion)
    (ha : Z2VALID SUBS(comp PAIR a, a)) :
    Z2VALID SUBS(comp PAIR (app Z2ALLNP a),
      SUBS(comp PAIR (comp Z2ISNUMP t), comp a SUBS(comp PAIR t, I))) := by
  rw [Z2VALID, z2allnp_app, z2isnump_comp]
  exact compressed_checked.allNP_inst_self a t ha

theorem z2_allnp_vac_imp {g c a : Completion}
    (hc : Z2VALID SUBS(comp PAIR c, c)) (ha : Z2VALID SUBS(comp PAIR a, a))
    (h : Z2VALID SUBS(comp PAIR g, app Z2ALLNP SUBS(comp PAIR (comp c Z2TL), a))) :
    Z2VALID SUBS(comp PAIR g, SUBS(comp PAIR c, app Z2ALLNP a)) := by
  rw [Z2VALID, z2allnp_app]; rw [Z2VALID, z2allnp_app, z2tl_eq] at h
  exact compressed_checked.allNP_vac_imp g c a hc ha h

theorem z2_nat_induct {a : Completion}
    (ha : Z2VALID SUBS(comp PAIR a, a))
    (h0 : Z2VALID (comp a SUBS(comp PAIR (app K K), I)))
    (hs : Z2VALID (app Z2ALLNP SUBS(comp PAIR a,
      comp a SUBS(comp PAIR (comp INR Z2HD), Z2TL)))) :
    Z2VALID (app Z2ALLNP a) := by
  rw [Z2VALID, z2allnp_app]
  rw [Z2VALID, z2allnp_app, z2hd_eq, z2tl_eq] at hs
  exact compressed_checked.nat_induct a ha h0 hs

theorem z2_ctx_induct {g a : Completion}
    (ha : Z2VALID SUBS(comp PAIR a, a))
    (h0 : Z2VALID SUBS(comp PAIR g, comp a SUBS(comp PAIR (app K K), I)))
    (hs : Z2VALID SUBS(comp PAIR g, app Z2ALLNP SUBS(comp PAIR a,
      comp a SUBS(comp PAIR (comp INR Z2HD), Z2TL)))) :
    Z2VALID SUBS(comp PAIR g, app Z2ALLNP a) := by
  rw [Z2VALID, z2allnp_app]
  rw [Z2VALID, z2allnp_app, z2hd_eq, z2tl_eq] at hs
  exact compressed_checked.ctx_induct g a ha h0 hs

theorem z2_leibniz_isnump (a c : Completion) :
    Z2VALID SUBS(comp PAIR (comp Z2EQP SUBS(comp PAIR a, c)),
      SUBS(comp PAIR (comp Z2ISNUMP c), comp Z2ISNUMP a)) := by
  rw [Z2VALID, z2eqp_comp_push, z2isnump_comp, z2isnump_comp]
  exact compressed_checked.leibniz_isNumP a c

theorem z2_nump_zero : Z2VALID (comp Z2ISNUMP (app K K)) := by
  rw [Z2VALID, z2isnump_comp]; exact compressed_checked.numP_zero

theorem z2_nump_succ : Z2VALID (app Z2ALLNP (comp Z2ISNUMP (comp INR Z2HD))) := by
  rw [Z2VALID, z2allnp_app, z2isnump_comp, z2hd_eq]; exact compressed_checked.numP_succ

end Hstar.Pomagma.CompletedZ2
