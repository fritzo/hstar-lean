module

public import Hstar.Oracle.WorkPortfolio
import Hstar.Oracle.FixRespectFlatModel
import Hstar.Oracle.FlatRepack
import Hstar.Oracle.WorkFusion
import Hstar.Oracle.WorkSupportSquare
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.UniqueProjection
import Hstar.Oracle.UniqueLimits
import Hstar.CombinatorEquations
import Hstar.Oracle.WorkSeedFusion

/-! # Source-theory bridge for annihilator second-order arithmetic

Exposes the compact combinator constants, unary predicates (`Z2PROOF`,
`Z2FORM`, `Z2VALID`, `UNIQUE`), and arbitrary-`Completion` soundness lemmas
matching the modular annihilator calculus (`Work.Foundation.cover`) and its
native support, mask, uniqueness, and seed-fusion extensions.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedWorkZ2

open Hstar.Observation
open Hstar.Observation.Completion
open Hstar.Observation.Completion.Shallow
open Hstar.Observation.Completion.Reflection
open Hstar.Observation.Completion.Reflection.Flat
open Hstar.Observation.Completion.Reflection.Work

local notation "BOT" => Completion.embed (Bot.bot : Behavior)
local notation "TOP" => Completion.embed (Top.top : Behavior)
local notation "I" => Completion.embed (Algebra.denote Term.identity : Behavior)
local notation "K" => Completion.embed (Algebra.denote Term.k : Behavior)
local notation "F" => Completion.embed Behavior.falseSelector
local notation "B" => Completion.embed (Algebra.denote Term.b : Behavior)
local notation "C" => Completion.embed (Algebra.denote Term.c : Behavior)
local notation "S" => Completion.embed (Algebra.denote Term.s : Behavior)
local notation "J" => Completion.embed (Algebra.denote Term.j : Behavior)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "V" => Completion.embed (Algebra.denote Term.closure : Behavior)
local notation "CI" => Completion.embed (Algebra.denote Term.box : Behavior)
local notation "PAIR" => Completion.embed (Algebra.denote Term.pair : Behavior)
local notation "DIV" => Completion.embed Behavior.div
local notation "CB" => Completion.embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))
local notation "SUBS(" f ", " g ")" => Completion.app (Completion.app S f) g
local notation "TRAN(" f ", " g ")" => Completion.app (Completion.app C f) g

/-! ## Unary predicates -/

def Z2PROOF (z : Completion) : Prop := Flat.Exchange.meaning z
def Z2FORM (p : Completion) : Prop := Flat.Form p
def Z2VALID (p : Completion) : Prop := Flat.Form p ∧ ∀ e, Flat.Holds p e
def UNIQUE (f : Completion) : Prop := UniqueFix f

/-! ## Compact combinator constants (desugared forms) -/

def ZHD : Completion := app CI K
def ZTL : Completion := app CI F
def ZUNC : Completion := comp C (app (app C (comp B B)) PAIR)
def ZPUSH : Completion := comp S (app B PAIR)
def ZEQ : Completion := comp (app B (app B K)) ZPUSH
def ZDENY : Completion := comp (app B K) (comp (app B K) ZUNC)
def ZNEG : Completion := comp ZDENY (app CB ZTL)
def ZIMP : Completion := comp (app B ZNEG) (comp (app CB ZNEG) ZPUSH)
def ZALL : Completion := comp ZDENY ZNEG
def ZFALSE : Completion := app (app ZEQ (app K BOT)) (app K TOP)
def ZTRUE : Completion := app (app ZEQ (app K BOT)) (app K BOT)
def ZHIT : Completion := TRAN(comp ZPUSH ZDENY, ZFALSE)
def ZZERO : Completion := app (app ZEQ SUBS(comp ZHD ZTL, ZHD)) (app K BOT)
def ZINNER : Completion :=
  comp ZALL TRAN(comp ZIMP (app CB (app (app ZPUSH ZHD) (comp (comp ZTL ZTL) ZTL))), ZZERO)
def ZSPEC : Completion :=
  comp ZALL SUBS(comp ZPUSH (comp (app ZIMP ZZERO) ZINNER), TRAN(comp ZIMP ZINNER, ZZERO))
def ZREQUEST : Completion := comp ZHIT ZSPEC
def ZLEFT : Completion := comp ZHD ZHD
def ZRIGHT : Completion := comp ZTL ZHD
def ZINV : Completion :=
  comp ZDENY TRAN(comp ZPUSH (app CB ZHD),
    app ZNEG (app (app ZEQ SUBS(ZTL, comp ZLEFT ZHD)) SUBS(ZTL, comp ZRIGHT ZHD)))
def ZPRE : Completion := SUBS(comp B (comp ZPUSH ZINV), comp B ZINV)
def ZPOST : Completion :=
  comp (app CB SUBS(comp ZEQ (comp (app CB ZLEFT) Y), comp (app CB ZRIGHT) Y)) ZPUSH
def ZLOW : Completion := SUBS(comp PAIR BOT, I)
def ZHIGH : Completion := SUBS(comp PAIR TOP, I)
def ZDETECT : Completion := app B DIV
def ZMASK : Completion := comp J (app B DIV)

/-! ## Exact definition equations (rfl) -/

theorem zhd_def : ZHD = app CI K := rfl
theorem ztl_def : ZTL = app CI F := rfl
theorem zunc_def : ZUNC = comp C (app (app C (comp B B)) PAIR) := rfl
theorem zpush_def : ZPUSH = comp S (app B PAIR) := rfl
theorem zeq_def : ZEQ = comp (app B (app B K)) ZPUSH := rfl
theorem zdeny_def : ZDENY = comp (app B K) (comp (app B K) ZUNC) := rfl
theorem zneg_def : ZNEG = comp ZDENY (app CB ZTL) := rfl
theorem zimp_def : ZIMP = comp (app B ZNEG) (comp (app CB ZNEG) ZPUSH) := rfl
theorem zall_def : ZALL = comp ZDENY ZNEG := rfl
theorem zfalse_def : ZFALSE = app (app ZEQ (app K BOT)) (app K TOP) := rfl
theorem ztrue_def : ZTRUE = app (app ZEQ (app K BOT)) (app K BOT) := rfl
theorem zhit_def : ZHIT = TRAN(comp ZPUSH ZDENY, ZFALSE) := rfl
theorem zzero_def : ZZERO = app (app ZEQ SUBS(comp ZHD ZTL, ZHD)) (app K BOT) := rfl
theorem zinner_def :
    ZINNER = comp ZALL TRAN(comp ZIMP (app CB (app (app ZPUSH ZHD) (comp (comp ZTL ZTL) ZTL))), ZZERO) := rfl
theorem zspec_def :
    ZSPEC = comp ZALL SUBS(comp ZPUSH (comp (app ZIMP ZZERO) ZINNER), TRAN(comp ZIMP ZINNER, ZZERO)) := rfl
theorem zrequest_def : ZREQUEST = comp ZHIT ZSPEC := rfl
theorem zleft_def : ZLEFT = comp ZHD ZHD := rfl
theorem zright_def : ZRIGHT = comp ZTL ZHD := rfl
theorem zinv_def :
    ZINV = comp ZDENY TRAN(comp ZPUSH (app CB ZHD),
      app ZNEG (app (app ZEQ SUBS(ZTL, comp ZLEFT ZHD)) SUBS(ZTL, comp ZRIGHT ZHD))) := rfl
theorem zpre_def : ZPRE = SUBS(comp B (comp ZPUSH ZINV), comp B ZINV) := rfl
theorem zpost_def :
    ZPOST = comp (app CB SUBS(comp ZEQ (comp (app CB ZLEFT) Y), comp (app CB ZRIGHT) Y)) ZPUSH := rfl
theorem zlow_def : ZLOW = SUBS(comp PAIR BOT, I) := rfl
theorem zhigh_def : ZHIGH = SUBS(comp PAIR TOP, I) := rfl
theorem zdetect_def : ZDETECT = app B DIV := rfl
theorem zmask_def : ZMASK = comp J (app B DIV) := rfl

/-! ## Private semantic identifications with `Shallow.Basis.concrete` and `Flat` -/

private theorem b_app_app (f g : Completion) : app (app B f) g = comp f g := rfl

private theorem cb_apply (f g x : Completion) : app (app (app CB f) g) x = app g (app f x) := by
  approximate_completion
  rw [Behavior.cb_app, Behavior.comp_apply]

private theorem cb_app_app (f g : Completion) : app (app CB f) g = comp g f := by
  apply ext_app; intro x
  rw [cb_apply, Completion.comp_apply]

private theorem box_at (x y : Completion) : app (app CI x) y = app y x := by
  approximate_completion
  exact Behavior.box_apply _ _

private theorem zhd_eq : ZHD = Basis.concrete.hd := by
  apply ext_app; intro x
  rw [ZHD, box_at]
  simp only [Basis.hd, Basis.concrete, tran_apply, Completion.identity_apply]

private theorem ztl_eq : ZTL = Basis.concrete.tl := by
  apply ext_app; intro x
  rw [ZTL, box_at]
  simp only [Basis.tl, Basis.concrete, tran_apply, Completion.identity_apply]
  congr 1
  rw [app_embed]
  rfl

private theorem zunc_eq : ZUNC = Basis.concrete.unc := by
  apply ext_app; intro p; apply ext_app; intro e; apply ext_app; intro x
  rw [ZUNC, Completion.comp_apply, tran_apply, tran_apply, Completion.comp_apply, b_app_app, Completion.comp_apply, b_app_app,
    Completion.comp_apply]
  exact (Cut.OpenModel.body_at p e x).symm

theorem zpush_apply (x y : Completion) : app (app ZPUSH x) y = SUBS(comp PAIR x, y) := by
  rw [ZPUSH, Completion.comp_apply, b_app_app]

private theorem zpush_eq (x y : Completion) : app (app ZPUSH x) y = Basis.concrete.push x y :=
  zpush_apply x y

private theorem push_eq (x y : Completion) : SUBS(comp PAIR x, y) = Basis.concrete.push x y := rfl

private theorem holds_atom_raw (p q e : Completion) :
    Flat.Holds (comp K SUBS(comp PAIR p, q)) e ↔ app p e = app q e :=
  Flat.holds_atom p q e

private theorem form_atom_raw (p q : Completion) :
    Flat.Form (comp K SUBS(comp PAIR p, q)) :=
  Flat.Form.atom p q

private theorem holds_push_raw (p q e : Completion) :
    Flat.Holds SUBS(comp PAIR p, q) e ↔ Flat.Holds p e ∧ Flat.Holds q e :=
  Flat.holds_push p q e

private theorem holds_dot_raw (p q e : Completion) :
    Flat.Holds (comp p q) e ↔ Flat.Holds p (app q e) :=
  Flat.holds_dot p q e

private theorem decodes_dot_raw (p q e : Completion) (P : Prop) :
    Flat.Decodes (app (comp p q) e) P ↔ Flat.Decodes (app p (app q e)) P :=
  Flat.decodes_dot_iff

private theorem holds_neg_raw {q : Completion} (hq : Flat.Form q) (e : Completion) :
    Flat.Holds (Basis.concrete.all (comp q Basis.concrete.tl)) e ↔ ¬ Flat.Holds q e :=
  Flat.holds_neg hq e

theorem zeq_apply (x y : Completion) : app (app ZEQ x) y = comp K SUBS(comp PAIR x, y) := by
  rw [ZEQ, Completion.comp_apply, b_app_app, Completion.comp_apply, b_app_app, zpush_apply]

private theorem zeq_eq (x y : Completion) : app (app ZEQ x) y = Basis.concrete.atom x y :=
  zeq_apply x y

theorem zdeny_apply (p : Completion) : app ZDENY p = comp K (comp K (app ZUNC p)) := by
  rw [ZDENY, Completion.comp_apply, Completion.comp_apply, b_app_app, b_app_app]

private theorem zdeny_eq (p : Completion) : app ZDENY p = Basis.concrete.all p := by
  rw [zdeny_apply, zunc_eq]
  rfl

theorem zneg_apply (p : Completion) : app ZNEG p = app ZDENY (comp p ZTL) := by
  rw [ZNEG, Completion.comp_apply, cb_app_app]

private theorem zneg_eq (p : Completion) :
    app ZNEG p = Basis.concrete.all (comp p Basis.concrete.tl) := by
  rw [zneg_apply, zdeny_eq, ztl_eq]

theorem zimp_apply (p q : Completion) :
    app (app ZIMP p) q = app ZNEG SUBS(comp PAIR p, app ZNEG q) := by
  rw [ZIMP, Completion.comp_apply, b_app_app, Completion.comp_apply, Completion.comp_apply, cb_app_app, Completion.comp_apply, zpush_apply]

private theorem zimp_eq (p q : Completion) :
    app (app ZIMP p) q = Flat.Semantic.imp p q := by
  rw [zimp_apply, zneg_eq, zneg_eq]
  rfl

theorem zall_apply (p : Completion) : app ZALL p = app ZDENY (app ZNEG p) := by
  rw [ZALL, Completion.comp_apply]

private theorem zall_eq (p : Completion) : app ZALL p = Flat.LocalJoin.allQ p := by
  rw [zall_apply, zdeny_eq, zneg_eq]
  rfl

private theorem zfalse_eq :
    ZFALSE = Basis.concrete.atom (app K BOT) (app K TOP) := by
  rw [ZFALSE, zeq_eq]

private theorem ztrue_eq :
    ZTRUE = Basis.concrete.atom (app K BOT) (app K BOT) := by
  rw [ZTRUE, zeq_eq]

theorem zhit_apply (p : Completion) : app ZHIT p = SUBS(comp PAIR (app ZDENY p), ZFALSE) := by
  rw [ZHIT, tran_apply, Completion.comp_apply, zpush_apply]

private theorem zhit_eq (p : Completion) :
    app ZHIT p = Basis.concrete.push (Basis.concrete.all p)
      (Basis.concrete.atom (app K BOT) (app K TOP)) := by
  rw [zhit_apply, zdeny_eq, zfalse_eq]
  rfl

theorem zrequest_apply (q : Completion) : app ZREQUEST q = app ZHIT (app ZSPEC q) := by
  rw [ZREQUEST, Completion.comp_apply]

private theorem zzero_eq : ZZERO = Flat.Annihilator.row := by
  rw [ZZERO, zeq_eq, zhd_eq, ztl_eq]
  rfl

private theorem zinner_eq (q : Completion) : app ZINNER q = Flat.Annihilator.tests q := by
  rw [ZINNER, Completion.comp_apply, tran_apply, Completion.comp_apply, cb_app_app,
    zall_eq, zimp_eq, zzero_eq, zpush_eq, zhd_eq, ztl_eq]
  rfl

private theorem zspec_eq (q : Completion) : app ZSPEC q = Flat.Annihilator.name q := by
  rw [ZSPEC, Completion.comp_apply, subs_apply, Completion.comp_apply, Completion.comp_apply, tran_apply, Completion.comp_apply,
    zall_eq, zpush_eq, zimp_eq, zimp_eq, zzero_eq, zinner_eq]
  rfl

private theorem zleft_eq : ZLEFT = comp Basis.concrete.hd Basis.concrete.hd := by
  rw [ZLEFT, zhd_eq]

private theorem zright_eq : ZRIGHT = comp Basis.concrete.tl Basis.concrete.hd := by
  rw [ZRIGHT, zhd_eq, ztl_eq]

private theorem zinv_eq (p : Completion) :
    app ZINV p = FixRespect.test Basis.concrete p
      (comp Basis.concrete.hd Basis.concrete.hd)
      (comp Basis.concrete.tl Basis.concrete.hd) := by
  rw [ZINV, Completion.comp_apply, tran_apply, Completion.comp_apply, cb_app_app,
    zdeny_eq, zpush_eq, zneg_eq, zeq_eq, zhd_eq, ztl_eq, zleft_eq, zright_eq]
  rfl

theorem zpre_apply (p b : Completion) :
    app (app ZPRE p) b = SUBS(comp PAIR (app ZINV p), comp (app ZINV p) b) := by
  rw [ZPRE, subs_apply, Completion.comp_apply, Completion.comp_apply, Completion.comp_apply, b_app_app, Completion.comp_apply,
    b_app_app, zpush_apply]

theorem zpost_apply (p b : Completion) :
    app (app ZPOST p) b =
      SUBS(comp PAIR p, comp K SUBS(comp PAIR (comp (app Y b) ZLEFT), comp (app Y b) ZRIGHT)) := by
  rw [ZPOST, Completion.comp_apply, cb_app_app, Completion.comp_apply, subs_apply, Completion.comp_apply, Completion.comp_apply,
    Completion.comp_apply, cb_app_app, cb_app_app, zeq_apply, zpush_apply]

theorem zdetect_apply (f : Completion) : app ZDETECT f = comp DIV f := rfl

theorem zmask_apply (f x : Completion) : app (app ZMASK f) x = comp DIV f ⊔ x := by
  rw [ZMASK, Completion.comp_apply, b_app_app, j_apply]

private theorem zdetect_eq (f : Completion) : app ZDETECT f = Work.Support.detect f := rfl
private theorem zmask_eq (f : Completion) : app ZMASK f = Work.Support.mask f := by
  rw [ZMASK, Completion.comp_apply]
  rfl

theorem zhd_push (x y : Completion) : comp ZHD SUBS(comp PAIR x, y) = x := by
  rw [zhd_eq, push_eq]
  exact Basis.concrete.hd_push x y

theorem ztl_push (x y : Completion) : comp ZTL SUBS(comp PAIR x, y) = y := by
  rw [ztl_eq, push_eq]
  exact Basis.concrete.tl_push x y

private theorem proof_push_iff (p q : Completion) :
    Z2PROOF SUBS(comp PAIR p, q) ↔ Flat.Seq p q :=
  Flat.Exchange.push_iff p q

private theorem proof_project {z : Completion} (h : Z2PROOF z) :
    Flat.Seq (comp ZHD z) (comp ZTL z) := by
  obtain ⟨p, q, rfl, s⟩ := h
  rw [zhd_eq, ztl_eq]
  change Flat.Seq (Basis.concrete.dot Basis.concrete.hd (Basis.concrete.push p q))
    (Basis.concrete.dot Basis.concrete.tl (Basis.concrete.push p q))
  rwa [Basis.concrete.hd_push, Basis.concrete.tl_push]

private theorem form_true : Flat.Form ZTRUE := by
  rw [ztrue_eq]
  exact Flat.Form.atom _ _

private theorem holds_true (e : Completion) : Flat.Holds ZTRUE e := by
  rw [ztrue_eq, Flat.holds_atom]

private theorem seq_true_iff (p : Completion) : Flat.Seq ZTRUE p ↔ Z2VALID p := by
  constructor
  · intro h
    exact ⟨h.2.1, fun e => h.apply (holds_true e)⟩
  · intro h
    exact ⟨form_true, h.1, fun e _ => h.2 e⟩

private theorem proof_hit_iff (p : Completion) :
    Z2PROOF (app ZHIT p) ↔ Flat.Form (Basis.concrete.all p) ∧ ∀ e, ∃ x, Flat.Holds p (pair x e) := by
  rw [zhit_eq]
  change Flat.Exchange.meaning (Basis.concrete.push _ _) ↔ _
  rw [Flat.Exchange.push_iff]
  constructor
  · intro h
    refine ⟨h.1, fun e => Classical.byContradiction fun k => ?_⟩
    exact Flat.not_holds_fail e (h.apply ((Flat.holds_all h.1 e).mpr fun x d => k ⟨x, d⟩))
  · rintro ⟨hf, hex⟩
    refine ⟨hf, Flat.Form.atom _ _, fun e u => ?_⟩
    obtain ⟨x, hx⟩ := hex e
    exact ((Flat.holds_all hf e).mp u x hx).elim

private theorem zlow_at (e : Completion) : app ZLOW e = pair BOT e := by
  rw [ZLOW, push_eq, Basis.push_at, bot_apply, Completion.identity_apply]

private theorem zhigh_at (e : Completion) : app ZHIGH e = pair TOP e := by
  rw [ZHIGH, push_eq, Basis.push_at, top_apply, Completion.identity_apply]

private theorem extremes_pair (f x e : Completion) :
    app (comp f ZLOW) e ≤ app f (pair x e) ∧ app f (pair x e) ≤ app (comp f ZHIGH) e := by
  rw [Completion.comp_apply, Completion.comp_apply, zlow_at, zhigh_at]
  exact ⟨app_mono le_rfl ((Shallow.pair_le_iff ..).mpr ⟨embed_bot_le _, le_rfl⟩),
    app_mono le_rfl ((Shallow.pair_le_iff ..).mpr ⟨le_embed_top _, le_rfl⟩)⟩

/-! ## Base-theory promotions (`order.theory`, `closures.theory`) -/

theorem app_y_i_bot : app Y I = BOT :=
  le_antisymm (Y_le (Completion.identity_apply BOT).le) (embed_bot_le _)

theorem y_comp_div (f : Completion) : app Y (comp DIV f) = app DIV (app Y f) :=
  Work.Support.fixed f

theorem v_comp_div (f : Completion) : app V (comp DIV f) = I ⊔ comp DIV f :=
  Work.Support.complete f

theorem div_comp_v (f : Completion) : comp DIV (app V f) = DIV ⊔ comp DIV f :=
  Work.Support.closure f

theorem transport_le_left {r f : Completion} (h : comp r f ≤ comp (comp r f) r) :
    app r (app Y f) ≤ app Y (comp r f) :=
  Work.Fusion.forward h

theorem transport_le_right {r f : Completion} (h : comp (comp r f) r ≤ comp r f) :
    app Y (comp r f) ≤ app r (app Y f) :=
  Work.Fusion.backward h

theorem transport_eq {r f : Completion} (h : comp (comp r f) r = comp r f) :
    app Y (comp r f) = app r (app Y f) :=
  Work.Fusion.equality h

theorem seed_rotate (r g x : Completion) :
    app r (app (app V (comp g r)) x) = app Y (comp r (comp (app J x) g)) :=
  Work.SeedFusion.rotate r g x

theorem seed_observe (r g x : Completion) :
    app (app V (comp r g)) (app r x) ≤ app r (app (app V (comp g r)) x) :=
  Work.SeedFusion.observe r g x

theorem seed_split (f g x : Completion) :
    app (app V (f ⊔ g)) x = app Y (comp (app V f) (comp (app J x) g)) :=
  Work.SeedFusion.split f g x

theorem seed_reindex (p g h : Completion) :
    app (app ZMASK (comp p h)) (comp g h) = comp (app (app ZMASK p) g) h := by
  rw [zmask_eq, zmask_eq]
  exact Work.SeedFusion.reindex p g h

theorem seed_masked (p f x : Completion) :
    app (app ZMASK p) (app (app V (app S f)) x) = app (app V (app S f)) (app (app ZMASK p) x) := by
  rw [zmask_eq]
  exact Work.SeedFusion.masked p f x

/-! ## Foundation: `cover` 16 clauses + equality export (`reflect`) -/

theorem z2_pull {z x : Completion} (h : Z2PROOF z) : Z2PROOF (comp z x) := by
  obtain ⟨p, q, rfl, s⟩ := h
  change Flat.Exchange.meaning (Basis.concrete.dot (Basis.concrete.push p q) x)
  rw [Basis.concrete.push_dot]
  exact ⟨_, _, rfl, s.pull x⟩

theorem z2_form_atom (x y : Completion) : Z2FORM (comp K SUBS(comp PAIR x, y)) :=
  form_atom_raw x y

theorem z2_form_to_ok {p : Completion} (h : Z2FORM p) : Z2PROOF SUBS(comp PAIR p, p) :=
  (proof_push_iff p p).mpr h.refl

theorem z2_ok_to_form {p : Completion} (h : Z2PROOF SUBS(comp PAIR p, p)) : Z2FORM p :=
  ((proof_push_iff p p).mp h).1

theorem z2_chain {z u : Completion}
    (h1 : Z2PROOF z) (h2 : Z2PROOF SUBS(comp PAIR (comp ZTL z), u)) :
    Z2PROOF SUBS(comp PAIR (comp ZHD z), u) :=
  (proof_push_iff _ _).mpr ((proof_project h1).trans ((proof_push_iff _ _).mp h2))

theorem z2_both {z u : Completion}
    (h1 : Z2PROOF z) (h2 : Z2PROOF SUBS(comp PAIR (comp ZHD z), u)) :
    Z2PROOF SUBS(comp PAIR (comp ZHD z), SUBS(comp PAIR (comp ZTL z), u)) :=
  (proof_push_iff _ _).mpr ((proof_project h1).pair ((proof_push_iff _ _).mp h2))

theorem z2_left {p q : Completion} (hp : Z2FORM p) (hq : Z2FORM q) :
    Z2PROOF SUBS(comp PAIR SUBS(comp PAIR p, q), p) :=
  (proof_push_iff _ _).mpr (Flat.Seq.left hp.refl hq.refl)

theorem z2_right {p q : Completion} (hp : Z2FORM p) (hq : Z2FORM q) :
    Z2PROOF SUBS(comp PAIR SUBS(comp PAIR p, q), q) :=
  (proof_push_iff _ _).mpr (Flat.Seq.right hp.refl hq.refl)

theorem z2_deny_intro {p q : Completion}
    (h : Z2PROOF SUBS(comp PAIR SUBS(comp PAIR (comp p ZTL), comp q SUBS(comp PAIR ZHD, ZTL)), ZFALSE)) :
    Z2PROOF SUBS(comp PAIR p, app ZDENY q) := by
  rw [proof_push_iff, zdeny_eq]
  rw [proof_push_iff, ztl_eq, zhd_eq, zfalse_eq] at h
  exact (Flat.Seq.fresh p q).mpr h

theorem z2_deny_elim {q : Completion} (hq : Z2FORM q) :
    Z2PROOF SUBS(comp PAIR SUBS(comp PAIR (comp (app ZDENY q) ZTL), comp q SUBS(comp PAIR ZHD, ZTL)), ZFALSE) := by
  rw [proof_push_iff, zdeny_eq, ztl_eq, zhd_eq, zfalse_eq]
  exact (Flat.Seq.fresh (Basis.concrete.all q) q).mp (Flat.Seq.reject hq.refl)

theorem z2_dne {p : Completion} (hp : Z2FORM p) :
    Z2PROOF SUBS(comp PAIR (app ZNEG (app ZNEG p)), p) := by
  rw [proof_push_iff, zneg_eq, zneg_eq]
  exact Flat.Seq.dne hp.refl

theorem z2_identity :
    Z2PROOF SUBS(comp PAIR (app ZDENY ZFALSE), comp K SUBS(comp PAIR I, I)) := by
  rw [proof_push_iff, zdeny_eq, zfalse_eq]
  exact Flat.Seq.identity (Flat.Form.atom _ _).all.refl I

theorem z2_replace {p : Completion} (hp : Z2FORM p) :
    Z2PROOF SUBS(comp PAIR SUBS(comp PAIR (comp K SUBS(comp PAIR ZLEFT, ZRIGHT)),
      comp p SUBS(comp PAIR ZRIGHT, ZTL)), comp p SUBS(comp PAIR ZLEFT, ZTL)) := by
  rw [proof_push_iff, zleft_eq, zright_eq, ztl_eq]
  exact Flat.Seq.replace hp.refl

theorem z2_fixed {p b : Completion} (h : Z2PROOF (app (app ZPRE p) b)) :
    Z2PROOF (app (app ZPOST p) b) := by
  rw [zpre_apply, proof_push_iff, zinv_eq] at h
  rw [zpost_apply, proof_push_iff, zleft_eq, zright_eq]
  exact FixRespect.plain_valid p (comp Basis.concrete.hd Basis.concrete.hd)
    (comp Basis.concrete.tl Basis.concrete.hd) b h

theorem z2_collect {q : Completion} (hq : Z2FORM q) :
    Z2PROOF (app ZHIT (app ZSPEC q)) := by
  rw [proof_hit_iff, zspec_eq]
  have hf := Flat.LocalJoin.form_univ
    (Flat.Semantic.form_both Flat.Annihilator.row_form (Flat.Annihilator.tests_form hq))
  refine ⟨hf.all, fun e => ⟨Polar.hull (fun x => Flat.Holds q (pair x e)), ?_⟩⟩
  exact (Flat.Annihilator.name_at hq _ e).mpr (Polar.zero _)

theorem z2_separation :
    Z2PROOF SUBS(comp PAIR
      SUBS(comp PAIR
        (comp K SUBS(comp PAIR SUBS(comp B ZHD, comp CI (comp ZHD ZTL)), SUBS(comp B ZHD, comp CI (comp ZTL ZTL)))),
        app ZNEG (comp K SUBS(comp PAIR (comp ZHD ZTL), comp ZTL ZTL))),
      comp K SUBS(comp PAIR SUBS(ZHD, app K TOP), SUBS(ZHD, app K BOT))) := by
  rw [proof_push_iff, zneg_eq, zhd_eq, ztl_eq]
  refine ⟨(form_atom_raw _ _).push (form_atom_raw _ _).neg, form_atom_raw _ _, fun e i => ?_⟩
  rw [holds_push_raw, holds_neg_raw (form_atom_raw _ _), holds_atom_raw, holds_atom_raw] at i
  rw [holds_atom_raw]
  simp only [subs_apply, Completion.comp_apply, k_apply] at i ⊢
  apply Polar.collapse _ i.2
  intro f
  have j := congrArg (fun z => app z f) i.1
  rw [b_app_app, b_app_app, Completion.comp_apply, Completion.comp_apply, box_at, box_at] at j
  exact j

theorem z2_reflect {x y : Completion}
    (h : Z2PROOF SUBS(comp PAIR ZTRUE, comp K SUBS(comp PAIR x, y))) : x = y := by
  have s := (proof_push_iff _ _).mp h
  apply ext_app; intro e
  exact (holds_atom_raw x y e).mp (s.apply (holds_true e))

/-! ## Formation, shape exports, and outer-shape rules -/

theorem z2_form_push {p q : Completion} (hp : Z2FORM p) (hq : Z2FORM q) :
    Z2FORM SUBS(comp PAIR p, q) :=
  hp.push hq

theorem z2_form_comp {p x : Completion} (hp : Z2FORM p) : Z2FORM (comp p x) :=
  hp.pull x

theorem z2_form_deny {p : Completion} (hp : Z2FORM p) : Z2FORM (app ZDENY p) := by
  rw [zdeny_eq]; exact hp.all

theorem z2_form_lhs {z : Completion} (h : Z2PROOF z) : Z2FORM (comp ZHD z) :=
  (proof_project h).1

theorem z2_form_rhs {z : Completion} (h : Z2PROOF z) : Z2FORM (comp ZTL z) :=
  (proof_project h).2.1

theorem z2_form_neg_in {p : Completion} (hp : Z2FORM p) : Z2FORM (app ZNEG p) := by
  rw [zneg_eq]; exact hp.neg

theorem z2_form_neg_out {p : Completion} (hp : Z2FORM (app ZNEG p)) : Z2FORM p := by
  rw [Z2FORM, zneg_eq] at hp
  exact Flat.form_neg_iff.mp hp

theorem z2_proof_form {z : Completion} (h : Z2PROOF z) : Z2FORM z := by
  obtain ⟨p, q, rfl, s⟩ := h
  exact s.1.push s.2.1

theorem z2_form_nstrict {p : Completion} (hp : Z2FORM p) : app p BOT ≠ BOT := by
  obtain ⟨_, d⟩ := hp BOT
  exact d.ne_bot

theorem z2_proof_nstrict {z : Completion} (h : Z2PROOF z) : app z BOT ≠ BOT :=
  z2_form_nstrict (z2_proof_form h)

private theorem paired_of_proof {z : Completion} (h : Z2PROOF z) : Work.Outer.Paired z := by
  obtain ⟨p, q, rfl, _⟩ := h
  intro e
  exact ⟨_, _, Basis.push_at p q e⟩

theorem z2_export_pack {p : Completion} (h : Z2PROOF p) :
    SUBS(comp PAIR (comp ZHD p), comp ZTL p) = p := by
  apply ext_app; intro e
  obtain ⟨x, y, d⟩ := paired_of_proof h e
  rw [push_eq, Basis.push_at, Completion.comp_apply, Completion.comp_apply, zhd_eq, ztl_eq, d,
    Basis.hd_pair, Basis.tl_pair]

theorem z2_export_le_k_div {p : Completion} (h : Z2PROOF p) : p ≤ app K DIV := by
  apply le_of_app_le; intro e
  obtain ⟨x, y, d⟩ := paired_of_proof h e
  rw [k_apply]
  apply (Work.strict_div _).mp
  rw [d, Horn.pair_at, bot_apply, bot_apply]

theorem z2_export_y_comp {p : Completion} (h : Z2PROOF p) : comp Y p = BOT := by
  apply ext_app; intro e
  obtain ⟨x, y, d⟩ := paired_of_proof h e
  rw [Completion.comp_apply, bot_apply, d]
  exact le_antisymm (Y_le (by rw [Horn.pair_at, bot_apply, bot_apply])) (embed_bot_le _)

theorem z2_export_strict_y {p : Completion} (h : Z2PROOF p) : app (app Y p) BOT = BOT := by
  rw [UniqueFix.unfold]
  exact (Work.Outer.paired_iff (z2_proof_form h) _).mp (paired_of_proof h)

theorem z2_export_strict_app {p x : Completion} (h : Z2PROOF p) : app (app p x) BOT = BOT :=
  (Work.Outer.paired_iff (z2_proof_form h) x).mp (paired_of_proof h)

theorem z2_outer_nclosure {p : Completion} (hp : Z2FORM p) : app V p ≠ p := by
  obtain ⟨_, d⟩ := hp TOP
  intro k
  exact Work.Outer.proper d (le_antisymm (le_embed_top _) (extensive k _))

theorem z2_outer_nle_top {p : Completion} (hp : Z2FORM p) : ¬ TOP ≤ app p TOP := by
  obtain ⟨_, d⟩ := hp TOP
  exact fun j => Work.Outer.proper d (le_antisymm (le_embed_top _) j)

theorem z2_outer_y_comp {p : Completion} (hp : Z2FORM p) : comp Y p = TRAN(p, BOT) := by
  apply ext_app; intro e
  rw [Completion.comp_apply, tran_apply]
  exact Work.Outer.solved hp e

theorem z2_outer_form_k_y {p : Completion} (hp : Z2FORM p) : Z2FORM (app K (app Y p)) := by
  intro e
  rw [k_apply, UniqueFix.unfold]
  exact hp _

theorem z2_outer_pack {p : Completion} (hp : Z2FORM p) (hs : app (app p BOT) BOT = BOT) :
    SUBS(comp PAIR (comp ZHD p), comp ZTL p) = p := by
  have hpair := (Work.Outer.paired_iff hp BOT).mpr hs
  apply ext_app; intro e
  obtain ⟨x, y, d⟩ := hpair e
  rw [push_eq, Basis.push_at, Completion.comp_apply, Completion.comp_apply, zhd_eq, ztl_eq, d,
    Basis.hd_pair, Basis.tl_pair]

theorem z2_outer_const {p : Completion} (hp : Z2FORM p) (hns : app (app p BOT) BOT ≠ BOT) :
    comp K (comp Y p) = p := by
  have hnp : ¬ Work.Outer.Paired p := mt (Work.Outer.paired_iff hp BOT).mp hns
  apply ext_app; intro e
  obtain ⟨x, d⟩ := ((Work.Outer.uniform hp).resolve_left hnp) e
  rw [Completion.comp_apply, Completion.comp_apply, Work.Outer.solved hp e, d, k_apply]

theorem z2_outer_valid_proof {p : Completion} (hv : Z2VALID p) (hs : app (app p BOT) BOT = BOT) :
    Z2PROOF p := by
  have hpack : SUBS(comp PAIR (comp ZHD p), comp ZTL p) = p := z2_outer_pack hv.1 hs
  have hv' : Z2VALID SUBS(comp PAIR (comp ZHD p), comp ZTL p) := hpack.symm ▸ hv
  have hf := Flat.form_push_iff.mp hv'.1
  rw [← hpack, proof_push_iff]
  refine ⟨hf.1, hf.2, fun e _ => ((Flat.holds_push _ _ e).mp (hv'.2 e)).2⟩

/-! ## Positive bridges, signed validity, and constant non-order lifts -/

theorem z2_equal_in {x y : Completion} (h : x = y) :
    Z2PROOF SUBS(comp PAIR ZTRUE, comp K SUBS(comp PAIR x, y)) := by
  rw [h, proof_push_iff]
  exact ⟨form_true, form_atom_raw y y, fun e _ => (holds_atom_raw y y e).mpr rfl⟩

theorem z2_order_in {x y : Completion} (h : x ≤ y) :
    Z2PROOF SUBS(comp PAIR ZTRUE, comp K SUBS(comp PAIR (x ⊔ y), y)) :=
  z2_equal_in (sup_eq_right.mpr h)

theorem z2_order_out {x y : Completion}
    (h : Z2PROOF SUBS(comp PAIR ZTRUE, comp K SUBS(comp PAIR (x ⊔ y), y))) : x ≤ y :=
  sup_eq_right.mp (z2_reflect h)

theorem z2_zero_in {f g : Completion} (h : g ≤ comp DIV f) :
    Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, app K BOT)),
      comp K SUBS(comp PAIR g, app K BOT)) := by
  rw [proof_push_iff]
  refine ⟨form_atom_raw _ _, form_atom_raw _ _, fun e he => ?_⟩
  rw [holds_atom_raw, k_apply] at he ⊢
  exact (Work.guarded_zero f g).mpr h e he

theorem z2_zero_out {f g : Completion}
    (h : Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, app K BOT)),
      comp K SUBS(comp PAIR g, app K BOT))) : g ≤ comp DIV f := by
  have s := (proof_push_iff _ _).mp h
  apply (Work.guarded_zero f g).mp
  intro e he
  have j := s.apply ((holds_atom_raw _ _ e).mpr (by rw [k_apply]; exact he))
  rwa [holds_atom_raw, k_apply] at j

theorem z2_strict_in {f : Completion} (h : app f BOT = BOT) :
    Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR I, app K BOT)),
      comp K SUBS(comp PAIR f, app K BOT)) := by
  apply z2_zero_in
  have e : comp DIV I = DIV := by
    apply ext_app; intro x; rw [Completion.comp_apply, Completion.identity_apply]
  rw [e]
  exact (Work.strict_div f).mp h

theorem z2_strict_out {f : Completion}
    (h : Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR I, app K BOT)),
      comp K SUBS(comp PAIR f, app K BOT))) : app f BOT = BOT := by
  have j := z2_zero_out h
  have e : comp DIV I = DIV := by
    apply ext_app; intro x; rw [Completion.comp_apply, Completion.identity_apply]
  rw [e] at j
  exact (Work.strict_div f).mpr j

theorem z2_nstrict_valid_in {f : Completion} (h : app f BOT ≠ BOT) :
    Z2VALID (app ZNEG (comp K SUBS(comp PAIR f, app K BOT))) := by
  rw [Z2VALID, zneg_eq]
  refine ⟨(form_atom_raw _ _).neg, fun e => ?_⟩
  rw [holds_neg_raw (form_atom_raw _ _), holds_atom_raw, k_apply]
  intro z
  exact h (le_antisymm ((app_mono le_rfl (embed_bot_le e)).trans_eq z) (embed_bot_le _))

theorem z2_nstrict_valid_out {f : Completion}
    (h : Z2VALID (app ZNEG (comp K SUBS(comp PAIR f, app K BOT)))) : app f BOT ≠ BOT := by
  rw [Z2VALID, zneg_eq] at h
  have j := h.2 BOT
  rw [holds_neg_raw (form_atom_raw _ _), holds_atom_raw, k_apply] at j
  exact j

theorem z2_constants_in {x y : Completion} (h : ¬ x ≤ y) :
    Z2PROOF SUBS(comp PAIR ZTRUE,
      app ZNEG (comp K SUBS(comp PAIR (app K x ⊔ app K y), app K y))) := by
  rw [proof_push_iff, zneg_eq]
  refine ⟨form_true, (form_atom_raw _ _).neg, fun e _ => ?_⟩
  rw [holds_neg_raw (form_atom_raw _ _), holds_atom_raw, sup_app, k_apply, k_apply, sup_eq_right]
  exact h

theorem z2_constants_out {x y : Completion}
    (h : Z2PROOF SUBS(comp PAIR ZTRUE,
      app ZNEG (comp K SUBS(comp PAIR (app K x ⊔ app K y), app K y)))) : ¬ x ≤ y := by
  have s := (proof_push_iff _ _).mp h
  rw [zneg_eq] at s
  have j := s.apply (holds_true BOT)
  rw [holds_neg_raw (form_atom_raw _ _), holds_atom_raw, sup_app, k_apply, k_apply, sup_eq_right] at j
  exact j

theorem z2_valid_order_in {x y : Completion} (h : x ≤ y) :
    Z2VALID (comp K SUBS(comp PAIR (x ⊔ y), y)) :=
  (seq_true_iff _).mp ((proof_push_iff _ _).mp (z2_order_in h))

theorem z2_valid_order_out {x y : Completion}
    (h : Z2VALID (comp K SUBS(comp PAIR (x ⊔ y), y))) : x ≤ y :=
  z2_order_out ((proof_push_iff _ _).mpr ((seq_true_iff _).mpr h))

theorem z2_valid_eq_in {x y : Completion} (h : x = y) :
    Z2VALID (comp K SUBS(comp PAIR x, y)) :=
  (seq_true_iff _).mp ((proof_push_iff _ _).mp (z2_equal_in h))

theorem z2_valid_eq_out {x y : Completion}
    (h : Z2VALID (comp K SUBS(comp PAIR x, y))) : x = y :=
  z2_reflect ((proof_push_iff _ _).mpr ((seq_true_iff _).mpr h))

theorem z2_valid_closure_in {f : Completion} (h : app V f = f) :
    Z2VALID (comp K SUBS(comp PAIR (app V f), f)) :=
  z2_valid_eq_in h

theorem z2_valid_closure_out {f : Completion}
    (h : Z2VALID (comp K SUBS(comp PAIR (app V f), f))) : app V f = f :=
  z2_valid_eq_out h

theorem z2_valid_strict_in {f : Completion} (h : app f BOT = BOT) :
    Z2VALID (comp K SUBS(comp PAIR (app f BOT), app K BOT)) := by
  refine ⟨form_atom_raw _ _, fun e => ?_⟩
  rw [holds_atom_raw, h, bot_apply, k_apply]

theorem z2_valid_strict_out {f : Completion}
    (h : Z2VALID (comp K SUBS(comp PAIR (app f BOT), app K BOT))) : app f BOT = BOT := by
  have j := z2_valid_eq_out h
  have le_b : app f BOT ≤ BOT := by
    apply le_of_app_le; intro x
    have ex := congrArg (fun z => app z x) j
    rw [k_apply] at ex
    rw [ex, bot_apply]
  exact le_antisymm le_b (embed_bot_le _)

theorem z2_valid_proof_in {p : Completion} (h : Z2PROOF SUBS(comp PAIR ZTRUE, p)) : Z2VALID p :=
  (seq_true_iff p).mp ((proof_push_iff _ _).mp h)

theorem z2_valid_proof_out {p : Completion} (h : Z2VALID p) : Z2PROOF SUBS(comp PAIR ZTRUE, p) :=
  (proof_push_iff _ _).mpr ((seq_true_iff p).mpr h)

theorem z2_modus {z : Completion} (h1 : Z2PROOF z) (h2 : Z2VALID (comp ZHD z)) :
    Z2VALID (comp ZTL z) :=
  ⟨(proof_project h1).2.1, fun e => (proof_project h1).apply (h2.2 e)⟩

theorem z2_weaken {p q : Completion} (hp : Z2FORM p) (hq : Z2VALID q) :
    Z2PROOF SUBS(comp PAIR p, q) :=
  (proof_push_iff _ _).mpr ⟨hp, hq.1, fun e _ => hq.2 e⟩

theorem z2_valid_form {p : Completion} (h : Z2VALID p) : Z2FORM p := h.1

theorem z2_valid_comp {p x : Completion} (h : Z2VALID p) : Z2VALID (comp p x) :=
  ⟨h.1.pull x, fun e => (Flat.holds_dot p x e).mpr (h.2 (app x e))⟩

theorem z2_valid_push_in {p q : Completion} (hp : Z2VALID p) (hq : Z2VALID q) :
    Z2VALID SUBS(comp PAIR p, q) :=
  ⟨hp.1.push hq.1, fun e => (Flat.holds_push p q e).mpr ⟨hp.2 e, hq.2 e⟩⟩

theorem z2_valid_push_left {p q : Completion} (h : Z2VALID SUBS(comp PAIR p, q)) : Z2VALID p :=
  ⟨(Flat.form_push_iff.mp h.1).1, fun e => ((Flat.holds_push p q e).mp (h.2 e)).1⟩

theorem z2_valid_push_right {p q : Completion} (h : Z2VALID SUBS(comp PAIR p, q)) : Z2VALID q :=
  ⟨(Flat.form_push_iff.mp h.1).2, fun e => ((Flat.holds_push p q e).mp (h.2 e)).2⟩

theorem z2_as_imp_in {p q : Completion} (h : Z2PROOF SUBS(comp PAIR p, q)) :
    Z2VALID (app (app ZIMP p) q) := by
  have s := (proof_push_iff _ _).mp h
  rw [Z2VALID, zimp_eq, Flat.Semantic.imp]
  refine ⟨(s.1.push s.2.1.neg).neg, fun e => ?_⟩
  rw [Flat.holds_neg (s.1.push s.2.1.neg), Flat.holds_push, Flat.holds_neg s.2.1]
  rintro ⟨hp, hnq⟩
  exact hnq (s.apply hp)

theorem z2_as_imp_out {p q : Completion} (h : Z2VALID (app (app ZIMP p) q)) :
    Z2PROOF SUBS(comp PAIR p, q) := by
  rw [Z2VALID, zimp_eq, Flat.Semantic.imp] at h
  have hf := Flat.form_push_iff.mp (Flat.form_neg_iff.mp h.1)
  have hq := Flat.form_neg_iff.mp hf.2
  rw [proof_push_iff]
  refine ⟨hf.1, hq, fun e hp => Classical.byContradiction fun hnq => ?_⟩
  have j := h.2 e
  rw [Flat.holds_neg (hf.1.push hq.neg), Flat.holds_push, Flat.holds_neg hq] at j
  exact j ⟨hp, hnq⟩

theorem z2_valid_key_in {z : Completion} (h1 : Z2PROOF z) (h2 : Z2VALID (comp ZHD z)) :
    Z2VALID z := by
  have hpack := z2_export_pack h1
  rw [← hpack]
  exact z2_valid_push_in h2 (z2_modus h1 h2)

theorem z2_valid_key_out {z : Completion} (h1 : Z2PROOF z) (h2 : Z2VALID z) :
    Z2VALID (comp ZHD z) := by
  have hpack := z2_export_pack h1
  rw [← hpack] at h2
  exact z2_valid_push_left h2

/-! ## Existential witnesses (`Cover.logic` & `Cover.bounds`) -/

theorem z2_hit_forward {p q : Completion}
    (h1 : Z2PROOF (app ZHIT p)) (h2 : Z2PROOF SUBS(comp PAIR p, q)) :
    Z2PROOF (app ZHIT q) := by
  have d := (proof_push_iff _ _).mp h2
  rw [proof_hit_iff] at h1 ⊢
  exact ⟨d.2.1.all, fun e => (h1.2 e).imp fun _ hx => d.apply hx⟩

theorem z2_hit_cut {p q : Completion}
    (h1 : Z2PROOF (app ZHIT p)) (h2 : Z2PROOF SUBS(comp PAIR p, comp q ZTL)) :
    Z2VALID q := by
  have hq := z2_hit_forward h1 h2
  rw [proof_hit_iff, ztl_eq] at hq
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨P, d⟩ := Flat.form_all_iff.mp hq.1 e e
    rw [decodes_dot_raw, Basis.tl_pair] at d
    exact ⟨P, d⟩
  · obtain ⟨x, hx⟩ := hq.2 e
    rwa [holds_dot_raw, Basis.tl_pair] at hx

theorem z2_hit_supply {p f : Completion}
    (h1 : Z2FORM p) (h2 : Z2VALID (comp p SUBS(comp PAIR f, I))) :
    Z2PROOF (app ZHIT p) := by
  rw [proof_hit_iff]
  refine ⟨h1.all, fun e => ⟨app f e, ?_⟩⟩
  have j := h2.2 e
  rw [holds_dot_raw, push_eq, Basis.push_at, Completion.identity_apply] at j
  exact j

theorem z2_hit_left {p q : Completion}
    (h : Z2PROOF (app ZHIT SUBS(comp PAIR p, q))) : Z2PROOF (app ZHIT p) := by
  rw [proof_hit_iff] at h ⊢
  have hp : ∀ x e, ∃ P, Flat.Decodes (app p (pair x e)) P := fun x e => by
    obtain ⟨_, d⟩ := Flat.form_all_iff.mp h.1 x e
    obtain ⟨_, _, a, _, _⟩ := Flat.decodes_push_iff.mp d
    exact ⟨_, a⟩
  exact ⟨Flat.form_all_iff.mpr hp, fun e => (h.2 e).imp fun _ hx => ((Flat.holds_push _ _ _).mp hx).1⟩

theorem z2_hit_right {p q : Completion}
    (h : Z2PROOF (app ZHIT SUBS(comp PAIR p, q))) : Z2PROOF (app ZHIT q) := by
  rw [proof_hit_iff] at h ⊢
  have hq : ∀ x e, ∃ Q, Flat.Decodes (app q (pair x e)) Q := fun x e => by
    obtain ⟨_, d⟩ := Flat.form_all_iff.mp h.1 x e
    obtain ⟨_, _, _, b, _⟩ := Flat.decodes_push_iff.mp d
    exact ⟨_, b⟩
  exact ⟨Flat.form_all_iff.mpr hq, fun e => (h.2 e).imp fun _ hx => ((Flat.holds_push _ _ _).mp hx).2⟩

theorem z2_hit_forget_out {q : Completion}
    (h : Z2PROOF (app ZHIT (comp q ZTL))) : Z2VALID q := by
  rw [proof_hit_iff, ztl_eq] at h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨P, d⟩ := Flat.form_all_iff.mp h.1 e e
    rw [decodes_dot_raw, Basis.tl_pair] at d
    exact ⟨P, d⟩
  · obtain ⟨x, hx⟩ := h.2 e
    rwa [holds_dot_raw, Basis.tl_pair] at hx

theorem z2_hit_forget_in {q : Completion}
    (h : Z2VALID q) : Z2PROOF (app ZHIT (comp q ZTL)) := by
  rw [proof_hit_iff, ztl_eq]
  exact ⟨(h.1.pull _).all, fun e => ⟨e, by rw [holds_dot_raw, Basis.tl_pair]; exact h.2 e⟩⟩

theorem z2_bound_lower_out {f g : Completion}
    (h : Z2PROOF (app ZHIT (comp K SUBS(comp PAIR (f ⊔ comp g ZTL), comp g ZTL)))) :
    comp f ZLOW ≤ g := by
  rw [proof_hit_iff, ztl_eq] at h
  apply le_of_app_le; intro e
  obtain ⟨x, hx⟩ := h.2 e
  rw [holds_atom_raw, sup_app, Completion.comp_apply, Basis.tl_pair, sup_eq_right] at hx
  exact (extremes_pair f x e).1.trans hx

theorem z2_bound_lower_in {f g : Completion} (h : comp f ZLOW ≤ g) :
    Z2PROOF (app ZHIT (comp K SUBS(comp PAIR (f ⊔ comp g ZTL), comp g ZTL))) := by
  rw [proof_hit_iff, ztl_eq]
  refine ⟨(form_atom_raw _ _).all, fun e => ⟨BOT, ?_⟩⟩
  have d := app_mono h (le_refl e)
  rw [Completion.comp_apply, zlow_at] at d
  rw [holds_atom_raw, sup_app, Completion.comp_apply, Basis.tl_pair, sup_eq_right]
  exact d

theorem z2_bound_upper_out {f g : Completion}
    (h : Z2PROOF (app ZHIT (comp K SUBS(comp PAIR (comp g ZTL ⊔ f), f)))) :
    g ≤ comp f ZHIGH := by
  rw [proof_hit_iff, ztl_eq] at h
  apply le_of_app_le; intro e
  obtain ⟨x, hx⟩ := h.2 e
  rw [holds_atom_raw, sup_app, Completion.comp_apply, Basis.tl_pair, sup_eq_right] at hx
  exact hx.trans (extremes_pair f x e).2

theorem z2_bound_upper_in {f g : Completion} (h : g ≤ comp f ZHIGH) :
    Z2PROOF (app ZHIT (comp K SUBS(comp PAIR (comp g ZTL ⊔ f), f))) := by
  rw [proof_hit_iff, ztl_eq]
  refine ⟨(form_atom_raw _ _).all, fun e => ⟨TOP, ?_⟩⟩
  have d := app_mono h (le_refl e)
  rw [Completion.comp_apply, zhigh_at] at d
  rw [holds_atom_raw, sup_app, Completion.comp_apply, Basis.tl_pair, sup_eq_right]
  exact d

theorem z2_bound_vanish_out {f : Completion}
    (h : Z2PROOF (app ZHIT (comp K SUBS(comp PAIR f, app K BOT)))) :
    comp f ZLOW = BOT := by
  rw [proof_hit_iff] at h
  apply ext_app; intro e
  obtain ⟨x, hx⟩ := h.2 e
  rw [holds_atom_raw, k_apply] at hx
  rw [bot_apply]
  exact le_antisymm ((extremes_pair f x e).1.trans_eq hx) (embed_bot_le _)

theorem z2_bound_vanish_in {f : Completion} (h : comp f ZLOW = BOT) :
    Z2PROOF (app ZHIT (comp K SUBS(comp PAIR f, app K BOT))) := by
  rw [proof_hit_iff]
  refine ⟨(form_atom_raw _ _).all, fun e => ⟨BOT, ?_⟩⟩
  have d := congrArg (fun z => app z e) h
  rw [Completion.comp_apply, zlow_at, bot_apply] at d
  rw [holds_atom_raw, k_apply]
  exact d

theorem z2_bound_nonzero_out {f : Completion}
    (h : Z2PROOF (app ZHIT (app ZNEG (comp K SUBS(comp PAIR f, app K BOT))))) :
    app (comp f ZHIGH) BOT ≠ BOT := by
  rw [proof_hit_iff, zneg_eq] at h
  obtain ⟨x, hx⟩ := h.2 BOT
  rw [holds_neg_raw (form_atom_raw _ _), holds_atom_raw, k_apply] at hx
  intro hb
  exact hx (le_antisymm ((extremes_pair f x BOT).2.trans_eq hb) (embed_bot_le _))

theorem z2_bound_nonzero_in {f : Completion} (h : app (comp f ZHIGH) BOT ≠ BOT) :
    Z2PROOF (app ZHIT (app ZNEG (comp K SUBS(comp PAIR f, app K BOT)))) := by
  rw [proof_hit_iff, zneg_eq]
  refine ⟨(form_atom_raw _ _).neg.all, fun e => ⟨TOP, ?_⟩⟩
  rw [holds_neg_raw (form_atom_raw _ _), holds_atom_raw, k_apply]
  intro hb
  apply h
  rw [Completion.comp_apply, zhigh_at]
  have hm := app_mono (le_refl f) ((Shallow.pair_le_iff TOP TOP BOT e).mpr ⟨le_rfl, embed_bot_le e⟩)
  exact le_antisymm (hm.trans_eq hb) (embed_bot_le _)

/-! ## Support & mask algebra -/

theorem zdetect_closure : app V ZDETECT = ZDETECT := by
  apply closure_of_extensive
  · intro x; exact Work.Support.extensive x
  · intro x; exact (Work.Support.idem x).le

theorem y_comp_zdetect : comp Y ZDETECT = comp DIV Y := by
  apply ext_app; intro f; rw [Completion.comp_apply, Completion.comp_apply]; exact Work.Support.fixed f

theorem v_comp_zdetect : comp V ZDETECT = comp (app J I) ZDETECT := by
  apply ext_app; intro f; rw [Completion.comp_apply, Completion.comp_apply, j_apply]; exact Work.Support.complete f

theorem zdetect_comp_v : comp ZDETECT V = comp (app J DIV) ZDETECT := by
  apply ext_app; intro f; rw [Completion.comp_apply, Completion.comp_apply, j_apply]; exact Work.Support.closure f

theorem zdetect_comp_j : comp ZDETECT J = comp (app J DIV) DIV := by
  apply ext_app; intro f; rw [Completion.comp_apply, Completion.comp_apply, j_apply]; exact Work.Support.detect_join f

theorem y_comp_zmask : comp Y ZMASK = ZDETECT := by
  apply ext_app; intro f; rw [Completion.comp_apply, zmask_eq, zdetect_eq]; exact Work.Support.least f

theorem zdetect_comp_zmask : comp ZDETECT ZMASK = comp ZDETECT J := by
  apply ext_app; intro f
  rw [Completion.comp_apply, Completion.comp_apply, zmask_eq, zdetect_eq, zdetect_eq,
    Work.Support.detect_mask, Work.Support.detect_join]

theorem zmask_comp_zmask : comp ZMASK ZMASK = app K (app J DIV) ⊔ DIV := by
  apply ext_app; intro f
  rw [Completion.comp_apply, zmask_eq, zmask_eq, Work.Support.square, sup_app, k_apply]

theorem zmask_cube : comp ZMASK (comp ZMASK ZMASK) = TOP := by
  apply ext_app; intro f
  rw [Completion.comp_apply, Completion.comp_apply, zmask_eq, zmask_eq, zmask_eq, Work.Support.cube, top_apply]

theorem y_zmask : app Y ZMASK = TOP :=
  Work.Support.y_mask ZMASK zmask_eq

theorem zmask_closure (f : Completion) : app V (app ZMASK f) = app ZMASK f := by
  apply closure_of_extensive
  · intro x; rw [zmask_apply]; exact le_sup_right
  · intro x; rw [zmask_apply, zmask_apply, ← sup_assoc, sup_idem]

theorem zmask_y (f : Completion) : app Y (app ZMASK f) = comp DIV f := by
  rw [zmask_eq]; exact Work.Support.least f

theorem zmask_bot (f : Completion) : app (app ZMASK f) BOT = comp DIV f := by
  rw [zmask_apply, sup_eq_left.mpr (embed_bot_le _)]

theorem zmask_join (f g : Completion) :
    app ZMASK (f ⊔ g) = comp (app ZMASK f) (app ZMASK g) := by
  apply ext_app; intro x
  rw [Completion.comp_apply, zmask_apply, zmask_apply, zmask_apply, ← sup_assoc]
  congr 1
  apply ext_app; intro z
  rw [sup_app, Completion.comp_apply, Completion.comp_apply, Completion.comp_apply, sup_app]
  exact Work.Support.distribute _ _

theorem zmask_top_in {f : Completion} (h : app f BOT ≠ BOT) : app ZMASK f = TOP := by
  rw [zmask_eq]
  exact (Work.Support.high f).mpr h

theorem zmask_top_out {f : Completion} (h : app ZMASK f = TOP) : app f BOT ≠ BOT := by
  rw [zmask_eq] at h
  exact (Work.Support.high f).mp h

theorem zmask_twice_top_in {f : Completion} (h : ¬ f ≤ BOT) :
    app ZMASK (app ZMASK f) = TOP := by
  rw [zmask_eq, zmask_eq]
  exact (Work.Support.twice f).mpr (fun e => h e.le)

theorem zmask_twice_top_out {f : Completion} (h : app ZMASK (app ZMASK f) = TOP) :
    ¬ f ≤ BOT := by
  rw [zmask_eq, zmask_eq] at h
  intro le_b
  exact (Work.Support.twice f).mp h (le_antisymm le_b (embed_bot_le _))

theorem zmask_le_in {f g : Completion} (h : g ≤ comp DIV f) :
    app ZMASK g ≤ app ZMASK f := by
  apply le_of_app_le; intro x
  rw [zmask_apply, zmask_apply]
  refine sup_le_sup ?_ le_rfl
  apply le_of_app_le; intro z
  rw [Completion.comp_apply, Completion.comp_apply]
  have hz := app_mono h (le_refl z)
  rw [Completion.comp_apply] at hz
  have hm := app_mono (le_refl DIV) hz
  have hid := congrArg (fun u => app u z) (Work.Support.idem f)
  exact hm.trans (by simpa [Work.Support.detect, Completion.comp_apply] using hid.le)

theorem zmask_le_out {f g : Completion} (h : app ZMASK g ≤ app ZMASK f) :
    g ≤ comp DIV f := by
  have hb := app_mono h (le_refl BOT)
  rw [zmask_bot, zmask_bot] at hb
  exact (Work.Support.extensive g).trans hb

theorem zmask_strict_in {f : Completion} (h : f = BOT) :
    app (app ZMASK f) BOT = BOT := by
  rw [zmask_bot, h]
  apply ext_app; intro x
  rw [Completion.comp_apply, bot_apply, Reflection.Complement.div_zero]

theorem zmask_strict_out {f : Completion} (h : app (app ZMASK f) BOT = BOT) : f = BOT := by
  rw [zmask_bot] at h
  exact (Work.Support.zeroDetection f).mp h

theorem zmask_unique_in {f : Completion} (h : app f BOT ≠ BOT) : UNIQUE (app ZMASK f) := by
  rw [UNIQUE, zmask_top_in h]
  exact UniqueFix.iff_upper.mpr fun _ _ => (le_embed_top _).trans (by rw [UniqueFix.unfold, top_apply])

theorem zmask_unique_out {f : Completion} (h : UNIQUE (app ZMASK f)) : app f BOT ≠ BOT := by
  have e := Work.Fixed.closure_unique (zmask_closure f)
  have ht := le_antisymm (le_embed_top _) (e.mp h)
  exact zmask_top_out ht

theorem zmask_zero_in {f g : Completion}
    (h : Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, app K BOT)),
      comp K SUBS(comp PAIR g, app K BOT))) : app ZMASK g ≤ app ZMASK f :=
  zmask_le_in (z2_zero_out h)

theorem zmask_zero_out {f g : Completion} (h : app ZMASK g ≤ app ZMASK f) :
    Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, app K BOT)),
      comp K SUBS(comp PAIR g, app K BOT)) :=
  z2_zero_in (zmask_le_out h)

/-! ## Uniqueness (`UNIQUE` / `NUNIQUE`) -/

theorem unique_k (x : Completion) : UNIQUE (app K x) := UniqueFix.constant x

theorem unique_rotate {f g : Completion} (h : UNIQUE (comp f g)) : UNIQUE (comp g f) :=
  UniqueFix.rotate h

theorem unique_square_in {f : Completion} (h : UNIQUE f) : UNIQUE (comp f f) :=
  UniqueFix.square.mpr h

theorem unique_square_out {f : Completion} (h : UNIQUE (comp f f)) : UNIQUE f :=
  UniqueFix.square.mp h

theorem unique_compose {f g : Completion} (h1 : UNIQUE f) (h2 : comp g f = comp f g) :
    UNIQUE (comp f g) :=
  h1.compose h2

theorem unique_sandwich {f g : Completion}
    (h1 : f ≤ g) (h2 : UNIQUE g) (h3 : app Y g ≤ app Y f) : UNIQUE f :=
  UniqueFix.iff_upper.mpr fun _ k => (h2.upper (k.trans (app_mono h1 le_rfl))).trans h3

theorem unique_upper {f x : Completion} (h1 : UNIQUE f) (h2 : x ≤ app f x) : x ≤ app Y f :=
  h1.upper h2

theorem unique_solve {f x : Completion} (h1 : UNIQUE f) (h2 : app f x = x) : x = app Y f :=
  h1.solve h2

theorem unique_commutes {f g : Completion} (h1 : UNIQUE f) (h2 : comp g f = comp f g) :
    app g (app Y f) = app Y f :=
  h1.commutes h2

theorem unique_coincide {f g : Completion}
    (h1 : UNIQUE f) (h2 : UNIQUE g) (h3 : comp g f = comp f g) : app Y f = app Y g :=
  h1.coincide h2 h3

theorem unique_strict {f : Completion} (h1 : UNIQUE f) (h2 : app f BOT = BOT) : f = BOT :=
  h1.strict h2

theorem unique_expansive {f : Completion} (h1 : UNIQUE f) (h2 : I ≤ f) : app Y f = TOP :=
  (Work.Fixed.expansive h2).mp h1

theorem nunique_nle_top_y {f : Completion} (h : ¬ UNIQUE f) : ¬ TOP ≤ app Y f :=
  fun t => h (UniqueFix.iff_upper.mpr fun _ _ => (le_embed_top _).trans t)

theorem unique_of_top_le_y {f : Completion} (h : app f TOP ≤ app Y f) : UNIQUE f :=
  UniqueFix.iff_upper.mpr fun _ k => k.trans ((app_mono le_rfl (le_embed_top _)).trans h)

theorem unique_top_le_y {f : Completion} (h1 : UNIQUE f) (h2 : f ≤ comp f f) :
    app f TOP ≤ app Y f :=
  (Work.Fixed.top_iff h2).mp h1

theorem unique_v_out {f : Completion} (h : UNIQUE (app V f)) : app Y f = TOP :=
  (Work.Fixed.closed_iff f).mp h

theorem unique_v_in {f : Completion} (h : app Y f = TOP) : UNIQUE (app V f) :=
  (Work.Fixed.closed_iff f).mpr h

theorem unique_closure_top {f : Completion} (h1 : app V f = f) (h2 : UNIQUE f) : f = TOP :=
  le_antisymm (le_embed_top _) ((Work.Fixed.closure_unique h1).mp h2)

theorem nunique_idem {f : Completion} (h1 : comp f f = f) (h2 : ¬ app f TOP ≤ app f BOT) :
    ¬ UNIQUE f :=
  fun u => h2 ((Work.Fixed.constant_iff h1).mp u)

theorem unique_fixproof_solve_in {f : Completion} (h : UNIQUE f) :
    Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, I)),
      comp K SUBS(comp PAIR I, app K (app Y f))) := by
  rw [proof_push_iff]
  refine ⟨form_atom_raw _ _, form_atom_raw _ _, fun e he => ?_⟩
  rw [holds_atom_raw, Completion.identity_apply] at he
  rw [holds_atom_raw, Completion.identity_apply, k_apply]
  exact h.solve he

theorem unique_fixproof_solve_out {f : Completion}
    (h : Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR f, I)),
      comp K SUBS(comp PAIR I, app K (app Y f)))) : UNIQUE f := by
  have s := (proof_push_iff _ _).mp h
  apply UniqueFix.iff_fixed.mpr
  refine ⟨_, (UniqueFix.unfold f).symm, fun x hx => ?_⟩
  have j := s.apply ((holds_atom_raw _ _ x).mpr (by rw [Completion.identity_apply]; exact hx))
  rwa [holds_atom_raw, Completion.identity_apply, k_apply] at j

theorem unique_fixproof_bound_in {f : Completion} (h : UNIQUE f) :
    Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR (I ⊔ f), f)),
      comp K SUBS(comp PAIR (I ⊔ app K (app Y f)), app K (app Y f))) := by
  rw [proof_push_iff]
  refine ⟨form_atom_raw _ _, form_atom_raw _ _, fun e he => ?_⟩
  rw [holds_atom_raw, sup_app, Completion.identity_apply, sup_eq_right] at he
  rw [holds_atom_raw, sup_app, Completion.identity_apply, k_apply, sup_eq_right]
  exact h.upper he

theorem unique_fixproof_bound_out {f : Completion}
    (h : Z2PROOF SUBS(comp PAIR (comp K SUBS(comp PAIR (I ⊔ f), f)),
      comp K SUBS(comp PAIR (I ⊔ app K (app Y f)), app K (app Y f)))) : UNIQUE f := by
  have s := (proof_push_iff _ _).mp h
  apply UniqueFix.iff_upper.mpr
  intro x hx
  have j := s.apply ((holds_atom_raw _ _ x).mpr
    (by rw [sup_app, Completion.identity_apply, sup_eq_right]; exact hx))
  rwa [holds_atom_raw, sup_app, Completion.identity_apply, k_apply, sup_eq_right] at j

/-! ## Z2 strength guarantee for the `cover` foundation -/

theorem cover_z2_guarantee (options : List Work.Block)
    {Γ : Power.Ctx} (q : Power.Source.Formula Γ) :
    (Power.Source.Proof [] q → Work.Proves (Work.design (.cover false false) options).rules (Work.target q)) ∧
    (Work.Proves (Work.design (.cover false false) options).rules (Work.target q) →
      ∀ ρ : Power.Env Γ, q.trueAt ρ) :=
  Work.guarantee (.cover false false) options q

end Hstar.Pomagma.CompletedWorkZ2
