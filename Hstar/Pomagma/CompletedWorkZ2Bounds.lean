module

public import Hstar.Pomagma.CompletedWorkZ2
public import Hstar.Pomagma.Completed
import Hstar.Pomagma.CompletedOrder
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure
import Hstar.TuringFixedPoint
import Hstar.CombinatorEquations

/-! # Order-reflection, separation, and closure bounds for annihilator Z2

Proves order-reflection laws, non-TOP / non-strict / non-closure bounds,
projection equations, determinism facts, pairwise separations, and formation /
validity closure rules for the compact `Z*` combinators over arbitrary
`Completion` values.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedWorkZ2

open Hstar.Observation
open Hstar.Observation.Completion
open Hstar.Observation.Completion.Shallow
open Hstar.Observation.Completion.Reflection
open Hstar.Observation.Completion.Reflection.Flat
open Hstar.Pomagma.Completed

local notation "BOT" => Completion.embed (Bot.bot : Behavior)
local notation "TOP" => Completion.embed (Top.top : Behavior)
local notation "I" => Completion.embed (Algebra.denote Term.identity : Behavior)
local notation "K" => Completion.embed (Algebra.denote Term.k : Behavior)
local notation "F" => Completion.embed Behavior.falseSelector
local notation "B" => Completion.embed (Algebra.denote Term.b : Behavior)
local notation "C" => Completion.embed (Algebra.denote Term.c : Behavior)
local notation "S" => Completion.embed (Algebra.denote Term.s : Behavior)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "V" => Completion.embed (Algebra.denote Term.closure : Behavior)
local notation "CI" => Completion.embed (Algebra.denote Term.box : Behavior)
local notation "PAIR" => Completion.embed (Algebra.denote Term.pair : Behavior)
local notation "CB" => Completion.embed (Behavior.app (Algebra.denote Term.c) (Algebra.denote Term.b))
local notation "SUBS(" f ", " g ")" => Completion.app (Completion.app S f) g
local notation "TRAN(" f ", " g ")" => Completion.app (Completion.app C f) g

/-! ## Private evaluation helpers -/

private theorem not_top_le_bot : ¬ TOP ≤ BOT := by
  intro h
  have := (Completion.embed_le_iff _ _).mp h
  exact not_le_of_gt (bot_lt_top (α := Behavior)) this

private theorem b_app_app (f g : Completion) : app (app B f) g = comp f g := rfl

private theorem cb_app_app (f g : Completion) : app (app CB f) g = comp g f := by
  apply ext_app; intro x
  rw [Completion.comp_apply]
  approximate_completion
  rw [Behavior.cb_app, Behavior.comp_apply]

private theorem top_ne_bot : TOP ≠ BOT := fun h => not_top_le_bot (le_of_eq h)

private theorem pair_at (x y f : Completion) : app (app (app PAIR x) y) f = app (app f x) y := by
  approximate_completion
  exact Behavior.pair_apply _ _ _

private theorem pair_bot (x y : Completion) : app (app (app PAIR x) y) BOT = BOT := by
  rw [pair_at, bot_apply, bot_apply]

private theorem pair_k (x y : Completion) : app (app (app PAIR x) y) K = x := by
  rw [pair_at, k_apply]

private theorem pair_f (x y : Completion) : app (app (app PAIR x) y) F = y := by
  rw [pair_at]
  approximate_completion
  simp [Behavior.falseSelector, Behavior.k_apply, Behavior.identity_apply]

private theorem pair_k_top (x y : Completion) :
    app (app (app PAIR x) y) (app K TOP) = TOP := by
  rw [pair_at, k_apply, top_apply]

private theorem not_top_le_pair (x y : Completion) : ¬ TOP ≤ app (app PAIR x) y := by
  intro h
  have h1 := app_mono h (le_rfl : BOT ≤ BOT)
  rw [top_apply, pair_bot] at h1
  exact not_top_le_bot h1

private theorem pair_ne_bot (x y : Completion) : app (app PAIR x) y ≠ BOT := by
  intro h
  have h1 := congrArg (fun u => app u (app K TOP)) h
  rw [pair_k_top, bot_apply] at h1
  exact top_ne_bot h1

private theorem zhd_apply (x : Completion) : app ZHD x = app x K := by
  rw [ZHD]
  approximate_completion
  exact Behavior.box_apply _ _

private theorem ztl_apply (x : Completion) : app ZTL x = app x F := by
  rw [ZTL]
  approximate_completion
  exact Behavior.box_apply _ _

private theorem zhd_pair (x y : Completion) : app ZHD (app (app PAIR x) y) = x := by
  rw [zhd_apply, pair_k]

private theorem ztl_pair (x y : Completion) : app ZTL (app (app PAIR x) y) = y := by
  rw [ztl_apply, pair_f]

private theorem zunc_at (p e x : Completion) :
    app (app (app ZUNC p) e) x = app p (app (app PAIR x) e) := by
  rw [ZUNC, Completion.comp_apply, tran_apply, tran_apply, Completion.comp_apply,
    b_app_app, Completion.comp_apply, b_app_app, Completion.comp_apply]

private theorem zpush_at (x y e : Completion) :
    app (app (app ZPUSH x) y) e = app (app PAIR (app x e)) (app y e) := by
  rw [zpush_apply, subs_apply, Completion.comp_apply]

private theorem zeq_at (x y e a : Completion) :
    app (app (app (app ZEQ x) y) e) a = app (app PAIR (app x e)) (app y e) := by
  rw [zeq_apply, Completion.comp_apply, k_apply, subs_apply, Completion.comp_apply]

private theorem zdeny_at (p e a b x : Completion) :
    app (app (app (app (app ZDENY p) e) a) b) x = app p (app (app PAIR x) e) := by
  rw [zdeny_apply, Completion.comp_apply, Completion.comp_apply, k_apply, k_apply, zunc_at]

private theorem zneg_at (p e a b x : Completion) :
    app (app (app (app (app ZNEG p) e) a) b) x = app p e := by
  rw [zneg_apply, zdeny_at, Completion.comp_apply, ztl_pair]

private theorem zimp_at (p q e a b x : Completion) :
    app (app (app (app (app (app ZIMP p) q) e) a) b) x =
      app (app PAIR (app p e)) (app (app ZNEG q) e) := by
  rw [zimp_apply, zneg_at, subs_apply, Completion.comp_apply]

private theorem zall_at (p e a1 b1 x1 a2 b2 x2 : Completion) :
    app (app (app (app (app (app (app (app ZALL p) e) a1) b1) x1) a2) b2) x2 =
      app p (app (app PAIR x1) e) := by
  rw [zall_apply, zdeny_at, zneg_at]

private theorem zhit_at (p e : Completion) :
    app (app ZHIT p) e = app (app PAIR (app (app ZDENY p) e)) (app ZFALSE e) := by
  rw [zhit_apply, subs_apply, Completion.comp_apply]

private theorem zinner_at (q e a1 b1 x1 a2 b2 x2 a3 b3 x3 : Completion) :
    app (app (app (app (app (app (app (app (app (app (app ZINNER q) e) a1) b1) x1) a2) b2) x2) a3) b3) x3 =
      app (app PAIR (app q (app (app PAIR x1) (app ZTL (app ZTL e)))))
        (app (app ZNEG ZZERO) (app (app PAIR x1) e)) := by
  have hz : app ZINNER q =
      app ZALL (app (app ZIMP (comp q (app (app ZPUSH ZHD) (comp (comp ZTL ZTL) ZTL)))) ZZERO) := by
    rw [ZINNER, Completion.comp_apply, tran_apply, Completion.comp_apply, cb_app_app]
  rw [hz, zall_at, zimp_at, Completion.comp_apply, zpush_at, zhd_pair,
    Completion.comp_apply, Completion.comp_apply, ztl_pair]

private theorem zspec_at (q e a1 b1 x1 a2 b2 x2 : Completion) :
    app (app (app (app (app (app (app (app ZSPEC q) e) a1) b1) x1) a2) b2) x2 =
      app (app PAIR (app (app (app ZIMP ZZERO) (app ZINNER q)) (app (app PAIR x1) e)))
        (app (app (app ZIMP (app ZINNER q)) ZZERO) (app (app PAIR x1) e)) := by
  have hz : app ZSPEC q =
      app ZALL (app (app ZPUSH (app (app ZIMP ZZERO) (app ZINNER q)))
        (app (app ZIMP (app ZINNER q)) ZZERO)) := by
    rw [ZSPEC, Completion.comp_apply, subs_apply, Completion.comp_apply, Completion.comp_apply,
      tran_apply, Completion.comp_apply]
  rw [hz, zall_at, zpush_at]

private theorem zinv_at (p e a1 b1 x1 : Completion) :
    app (app (app (app (app ZINV p) e) a1) b1) x1 =
      app (app PAIR (app p x1))
        (app (app ZNEG (app (app ZEQ SUBS(ZTL, comp ZLEFT ZHD)) SUBS(ZTL, comp ZRIGHT ZHD)))
          (app (app PAIR x1) e)) := by
  have hz : app ZINV p =
      app ZDENY (app (app ZPUSH (comp p ZHD))
        (app ZNEG (app (app ZEQ SUBS(ZTL, comp ZLEFT ZHD)) SUBS(ZTL, comp ZRIGHT ZHD)))) := by
    rw [ZINV, Completion.comp_apply, tran_apply, Completion.comp_apply, cb_app_app]
  rw [hz, zdeny_at, zpush_at, Completion.comp_apply, zhd_pair]

private theorem not_top_le_of_app {f x : Completion} (h : ¬ TOP ≤ app f x) : ¬ TOP ≤ f :=
  fun ht => h (by simpa only [top_apply] using app_mono ht (le_rfl : x ≤ x))

private theorem ne_bot_of_app {f x : Completion} (h : app f x ≠ BOT) : f ≠ BOT :=
  fun hb => h (by rw [hb, bot_apply])

private theorem nclosure_of_not_top_le_top {f : Completion} (h : ¬ TOP ≤ app f TOP) :
    app V f ≠ f :=
  fun hc => h (extensive hc TOP)

private theorem not_top_le_comp_of_forall {op x : Completion}
    (h : ∀ y, ¬ TOP ≤ app op y) : ¬ TOP ≤ comp op x := by
  apply not_top_le_of_app (x := TOP)
  rw [Completion.comp_apply]
  exact h (app x TOP)

private theorem nclosure_comp_of_forall {op x : Completion}
    (h : ∀ y, ¬ TOP ≤ app op y) : app V (comp op x) ≠ comp op x := by
  apply nclosure_of_not_top_le_top
  rw [Completion.comp_apply]
  exact h (app x TOP)

private theorem nstrict_comp_of_forall {op x : Completion}
    (h : ∀ y, app op y ≠ BOT) : app (comp op x) BOT ≠ BOT := by
  rw [Completion.comp_apply]
  exact h (app x BOT)

/-! ## Compact unfolding and projection equations -/

theorem zlow_apply (x : Completion) : app ZLOW x = app (app PAIR BOT) x := by
  rw [ZLOW, subs_apply, Completion.comp_apply, bot_apply, Completion.identity_apply]

theorem zhigh_apply (x : Completion) : app ZHIGH x = app (app PAIR TOP) x := by
  rw [ZHIGH, subs_apply, Completion.comp_apply, top_apply, Completion.identity_apply]

theorem zhd_comp_zhit (p : Completion) : comp ZHD (app ZHIT p) = app ZDENY p := by
  rw [zhit_apply, zhd_push]

theorem ztl_comp_zhit (p : Completion) : comp ZTL (app ZHIT p) = ZFALSE := by
  rw [zhit_apply, ztl_push]

theorem zhd_comp_zrequest (q : Completion) :
    comp ZHD (app ZREQUEST q) = app ZDENY (app ZSPEC q) := by
  rw [zrequest_apply, zhd_comp_zhit]

theorem ztl_comp_zrequest (q : Completion) : comp ZTL (app ZREQUEST q) = ZFALSE := by
  rw [zrequest_apply, ztl_comp_zhit]

/-! ## Exact order-reflection laws -/

theorem zpush_le_reflect {x y : Completion} (h : app ZPUSH x ≤ app ZPUSH y) : x ≤ y := by
  apply le_of_app_le; intro e
  have h1 := app_mono (app_mono (app_mono h (le_rfl : BOT ≤ BOT)) (le_rfl : e ≤ e)) (le_rfl : K ≤ K)
  simpa only [zpush_at, pair_k] using h1

theorem zeq_le_reflect {x y : Completion} (h : app ZEQ x ≤ app ZEQ y) : x ≤ y := by
  apply le_of_app_le; intro e
  have h1 := app_mono (app_mono (app_mono (app_mono h (le_rfl : BOT ≤ BOT)) (le_rfl : e ≤ e))
    (le_rfl : BOT ≤ BOT)) (le_rfl : K ≤ K)
  simpa only [zeq_at, pair_k] using h1

theorem zneg_le_reflect {p q : Completion} (h : app ZNEG p ≤ app ZNEG q) : p ≤ q := by
  apply le_of_app_le; intro e
  have h1 := app_mono (app_mono (app_mono (app_mono h (le_rfl : e ≤ e)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  simpa only [zneg_at] using h1

theorem zimp_le_reflect {p q : Completion} (h : app ZIMP p ≤ app ZIMP q) : p ≤ q := by
  apply le_of_app_le; intro e
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono h (le_rfl : BOT ≤ BOT)) (le_rfl : e ≤ e))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  have h2 := app_mono h1 (le_rfl : K ≤ K)
  simpa only [zimp_at, pair_k] using h2

theorem zinv_le_reflect {p q : Completion} (h : app ZINV p ≤ app ZINV q) : p ≤ q := by
  apply le_of_app_le; intro x
  have h1 := app_mono (app_mono (app_mono (app_mono h (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : x ≤ x)
  have h2 := app_mono h1 (le_rfl : K ≤ K)
  simpa only [zinv_at, pair_k] using h2

theorem zpre_le_reflect {p q : Completion} (h : app ZPRE p ≤ app ZPRE q) : p ≤ q := by
  apply zinv_le_reflect
  have h1 := app_mono h (le_rfl : BOT ≤ BOT)
  have h2 := comp_mono (le_rfl : ZHD ≤ ZHD) h1
  simpa only [zpre_apply, zhd_push] using h2

theorem zpost_le_reflect {p q : Completion} (h : app ZPOST p ≤ app ZPOST q) : p ≤ q := by
  have h1 := app_mono h (le_rfl : BOT ≤ BOT)
  have h2 := comp_mono (le_rfl : ZHD ≤ ZHD) h1
  simpa only [zpost_apply, zhd_push] using h2

theorem zlow_le_reflect {x y : Completion} (h : app ZLOW x ≤ app ZLOW y) : x ≤ y := by
  have h1 := app_mono h (le_rfl : F ≤ F)
  simpa only [zlow_apply, pair_f] using h1

theorem zhigh_le_reflect {x y : Completion} (h : app ZHIGH x ≤ app ZHIGH y) : x ≤ y := by
  have h1 := app_mono h (le_rfl : F ≤ F)
  simpa only [zhigh_apply, pair_f] using h1

/-! ## Pair-domain bi-implications via `ZUNC` -/

theorem zdeny_le_of_zunc_le {p q : Completion} (h : app ZUNC p ≤ app ZUNC q) :
    app ZDENY p ≤ app ZDENY q := by
  rw [zdeny_apply, zdeny_apply]
  exact comp_mono le_rfl (comp_mono le_rfl h)

theorem zunc_le_of_zdeny_le {p q : Completion} (h : app ZDENY p ≤ app ZDENY q) :
    app ZUNC p ≤ app ZUNC q := by
  apply le_of_app_le; intro e; apply le_of_app_le; intro x
  have h1 := app_mono (app_mono (app_mono (app_mono h (le_rfl : e ≤ e)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : x ≤ x)
  simpa only [zdeny_at, zunc_at] using h1

theorem zall_le_of_zunc_le {p q : Completion} (h : app ZUNC p ≤ app ZUNC q) :
    app ZALL p ≤ app ZALL q := by
  apply le_of_app_le; intro e; apply le_of_app_le; intro a1; apply le_of_app_le; intro b1
  apply le_of_app_le; intro x1; apply le_of_app_le; intro a2; apply le_of_app_le; intro b2
  apply le_of_app_le; intro x2
  rw [zall_at, zall_at, ← zunc_at, ← zunc_at]
  exact app_mono (app_mono h le_rfl) le_rfl

theorem zunc_le_of_zall_le {p q : Completion} (h : app ZALL p ≤ app ZALL q) :
    app ZUNC p ≤ app ZUNC q := by
  apply le_of_app_le; intro e; apply le_of_app_le; intro x
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h (le_rfl : e ≤ e))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : x ≤ x))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  simpa only [zall_at, zunc_at] using h1

theorem zhit_le_of_zunc_le {p q : Completion} (h : app ZUNC p ≤ app ZUNC q) :
    app ZHIT p ≤ app ZHIT q := by
  rw [zhit_apply, zhit_apply]
  exact app_mono (app_mono le_rfl (comp_mono le_rfl (zdeny_le_of_zunc_le h))) le_rfl

theorem zunc_le_of_zhit_le {p q : Completion} (h : app ZHIT p ≤ app ZHIT q) :
    app ZUNC p ≤ app ZUNC q := by
  apply zunc_le_of_zdeny_le
  have h1 := comp_mono (le_rfl : ZHD ≤ ZHD) h
  simpa only [zhd_comp_zhit] using h1

theorem zinner_le_of_zunc_le {p q : Completion} (h : app ZUNC p ≤ app ZUNC q) :
    app ZINNER p ≤ app ZINNER q := by
  apply le_of_app_le; intro e; apply le_of_app_le; intro a1; apply le_of_app_le; intro b1
  apply le_of_app_le; intro x1; apply le_of_app_le; intro a2; apply le_of_app_le; intro b2
  apply le_of_app_le; intro x2; apply le_of_app_le; intro a3; apply le_of_app_le; intro b3
  apply le_of_app_le; intro x3
  rw [zinner_at, zinner_at]
  exact app_mono (app_mono le_rfl (by
    rw [← zunc_at, ← zunc_at]
    exact app_mono (app_mono h le_rfl) le_rfl)) le_rfl

theorem zunc_le_of_zinner_le {p q : Completion} (h : app ZINNER p ≤ app ZINNER q) :
    app ZUNC p ≤ app ZUNC q := by
  apply le_of_app_le; intro y; apply le_of_app_le; intro x
  let e := app (app PAIR BOT) (app (app PAIR BOT) y)
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono
    (app_mono (app_mono (app_mono h (le_rfl : e ≤ e)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : x ≤ x)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  have h2 := app_mono h1 (le_rfl : K ≤ K)
  simpa only [zinner_at, pair_k, e, ztl_pair, zunc_at] using h2

theorem zspec_le_of_zunc_le {p q : Completion} (h : app ZUNC p ≤ app ZUNC q) :
    app ZSPEC p ≤ app ZSPEC q := by
  have hi := zinner_le_of_zunc_le h
  apply le_of_app_le; intro e; apply le_of_app_le; intro a1; apply le_of_app_le; intro b1
  apply le_of_app_le; intro x1; apply le_of_app_le; intro a2; apply le_of_app_le; intro b2
  apply le_of_app_le; intro x2
  rw [zspec_at, zspec_at]
  exact app_mono (app_mono le_rfl (app_mono (app_mono le_rfl hi) le_rfl))
    (app_mono (app_mono (app_mono le_rfl hi) le_rfl) le_rfl)

theorem zunc_le_of_zspec_le {p q : Completion} (h : app ZSPEC p ≤ app ZSPEC q) :
    app ZUNC p ≤ app ZUNC q := by
  apply le_of_app_le; intro y; apply le_of_app_le; intro x1
  let e := app (app PAIR BOT) y
  have hs := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h (le_rfl : e ≤ e))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  have hf := app_mono hs (le_rfl : F ≤ F)
  rw [zspec_at, zspec_at, pair_f, pair_f] at hf
  have hk := app_mono (app_mono (app_mono (app_mono hf (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : K ≤ K)
  rw [zimp_at, zimp_at, pair_k, pair_k] at hk
  have hi := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono
    (app_mono (app_mono hk (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : x1 ≤ x1)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  have hres := app_mono hi (le_rfl : K ≤ K)
  simpa only [zinner_at, pair_k, e, ztl_pair, zunc_at] using hres

theorem zrequest_le_of_zunc_le {p q : Completion} (h : app ZUNC p ≤ app ZUNC q) :
    app ZREQUEST p ≤ app ZREQUEST q := by
  rw [zrequest_apply, zrequest_apply]
  exact app_mono le_rfl (zspec_le_of_zunc_le h)

theorem zunc_le_of_zrequest_le {p q : Completion} (h : app ZREQUEST p ≤ app ZREQUEST q) :
    app ZUNC p ≤ app ZUNC q := by
  have hd : app ZUNC (app ZSPEC p) ≤ app ZUNC (app ZSPEC q) := by
    rw [zrequest_apply, zrequest_apply] at h
    exact zunc_le_of_zhit_le h
  apply le_of_app_le; intro y; apply le_of_app_le; intro x1
  have hs := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono
    (app_mono (app_mono hd (le_rfl : y ≤ y)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  rw [zunc_at, zunc_at] at hs
  have hf := app_mono hs (le_rfl : F ≤ F)
  rw [zspec_at, zspec_at, pair_f, pair_f] at hf
  have hk := app_mono (app_mono (app_mono (app_mono hf (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : K ≤ K)
  rw [zimp_at, zimp_at, pair_k, pair_k] at hk
  have hi := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono
    (app_mono (app_mono hk (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : x1 ≤ x1)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  have hres := app_mono hi (le_rfl : K ≤ K)
  simpa only [zinner_at, pair_k, ztl_pair, zunc_at] using hres

/-! ## Non-TOP, non-strict, and non-closure 1-variable bounds -/

theorem not_top_le_zpush_top (x : Completion) : ¬ TOP ≤ app (app ZPUSH x) TOP := by
  apply not_top_le_of_app (x := TOP)
  rw [zpush_at]
  exact not_top_le_pair _ _

theorem not_top_le_app_zpush (x : Completion) : ¬ TOP ≤ app ZPUSH x :=
  not_top_le_of_app (not_top_le_zpush_top x)
theorem nstrict_app_zpush (x : Completion) : app (app ZPUSH x) BOT ≠ BOT :=
  ne_bot_of_app (x := BOT) (by rw [zpush_at]; exact pair_ne_bot _ _)
theorem nclosure_app_zpush (x : Completion) : app V (app ZPUSH x) ≠ app ZPUSH x :=
  nclosure_of_not_top_le_top (not_top_le_zpush_top x)
theorem not_top_le_comp_zpush (x : Completion) : ¬ TOP ≤ comp ZPUSH x :=
  not_top_le_comp_of_forall not_top_le_app_zpush
theorem nstrict_comp_zpush (x : Completion) : app (comp ZPUSH x) BOT ≠ BOT :=
  nstrict_comp_of_forall (fun y => ne_bot_of_app (nstrict_app_zpush y))
theorem nclosure_comp_zpush (x : Completion) : app V (comp ZPUSH x) ≠ comp ZPUSH x :=
  nclosure_comp_of_forall not_top_le_app_zpush

theorem not_top_le_zeq_top (x : Completion) : ¬ TOP ≤ app (app ZEQ x) TOP := by
  apply not_top_le_of_app (x := TOP); apply not_top_le_of_app (x := TOP)
  rw [zeq_at]
  exact not_top_le_pair _ _

theorem not_top_le_app_zeq (x : Completion) : ¬ TOP ≤ app ZEQ x :=
  not_top_le_of_app (not_top_le_zeq_top x)
theorem nstrict_app_zeq (x : Completion) : app (app ZEQ x) BOT ≠ BOT :=
  ne_bot_of_app (x := BOT) (ne_bot_of_app (x := BOT) (by rw [zeq_at]; exact pair_ne_bot _ _))
theorem nclosure_app_zeq (x : Completion) : app V (app ZEQ x) ≠ app ZEQ x :=
  nclosure_of_not_top_le_top (not_top_le_zeq_top x)
theorem not_top_le_comp_zeq (x : Completion) : ¬ TOP ≤ comp ZEQ x :=
  not_top_le_comp_of_forall not_top_le_app_zeq
theorem nstrict_comp_zeq (x : Completion) : app (comp ZEQ x) BOT ≠ BOT :=
  nstrict_comp_of_forall (fun y => ne_bot_of_app (nstrict_app_zeq y))
theorem nclosure_comp_zeq (x : Completion) : app V (comp ZEQ x) ≠ comp ZEQ x :=
  nclosure_comp_of_forall not_top_le_app_zeq

theorem not_top_le_zimp_top (x : Completion) : ¬ TOP ≤ app (app ZIMP x) TOP := by
  apply not_top_le_of_app (x := TOP); apply not_top_le_of_app (x := TOP)
  apply not_top_le_of_app (x := TOP); apply not_top_le_of_app (x := TOP)
  rw [zimp_at]
  exact not_top_le_pair _ _

theorem not_top_le_app_zimp (x : Completion) : ¬ TOP ≤ app ZIMP x :=
  not_top_le_of_app (not_top_le_zimp_top x)
theorem nstrict_app_zimp (x : Completion) : app (app ZIMP x) BOT ≠ BOT :=
  ne_bot_of_app (x := BOT) (ne_bot_of_app (x := BOT) (ne_bot_of_app (x := BOT)
    (ne_bot_of_app (x := BOT) (by rw [zimp_at]; exact pair_ne_bot _ _))))
theorem nclosure_app_zimp (x : Completion) : app V (app ZIMP x) ≠ app ZIMP x :=
  nclosure_of_not_top_le_top (not_top_le_zimp_top x)
theorem not_top_le_comp_zimp (x : Completion) : ¬ TOP ≤ comp ZIMP x :=
  not_top_le_comp_of_forall not_top_le_app_zimp
theorem nstrict_comp_zimp (x : Completion) : app (comp ZIMP x) BOT ≠ BOT :=
  nstrict_comp_of_forall (fun y => ne_bot_of_app (nstrict_app_zimp y))
theorem nclosure_comp_zimp (x : Completion) : app V (comp ZIMP x) ≠ comp ZIMP x :=
  nclosure_comp_of_forall not_top_le_app_zimp

theorem not_top_le_zhit_top (x : Completion) : ¬ TOP ≤ app (app ZHIT x) TOP := by
  rw [zhit_at]
  exact not_top_le_pair _ _

theorem not_top_le_app_zhit (x : Completion) : ¬ TOP ≤ app ZHIT x :=
  not_top_le_of_app (not_top_le_zhit_top x)
theorem nstrict_app_zhit (x : Completion) : app (app ZHIT x) BOT ≠ BOT := by
  rw [zhit_at]; exact pair_ne_bot _ _
theorem nclosure_app_zhit (x : Completion) : app V (app ZHIT x) ≠ app ZHIT x :=
  nclosure_of_not_top_le_top (not_top_le_zhit_top x)
theorem not_top_le_comp_zhit (x : Completion) : ¬ TOP ≤ comp ZHIT x :=
  not_top_le_comp_of_forall not_top_le_app_zhit
theorem nstrict_comp_zhit (x : Completion) : app (comp ZHIT x) BOT ≠ BOT :=
  nstrict_comp_of_forall (fun y => ne_bot_of_app (nstrict_app_zhit y))
theorem nclosure_comp_zhit (x : Completion) : app V (comp ZHIT x) ≠ comp ZHIT x :=
  nclosure_comp_of_forall not_top_le_app_zhit

theorem not_top_le_zinner_top (x : Completion) : ¬ TOP ≤ app (app ZINNER x) TOP := by
  iterate 9 (apply not_top_le_of_app (x := TOP))
  rw [zinner_at]
  exact not_top_le_pair _ _

theorem not_top_le_app_zinner (x : Completion) : ¬ TOP ≤ app ZINNER x :=
  not_top_le_of_app (not_top_le_zinner_top x)
theorem nstrict_app_zinner (x : Completion) : app (app ZINNER x) BOT ≠ BOT := by
  iterate 9 (apply ne_bot_of_app (x := BOT))
  rw [zinner_at]; exact pair_ne_bot _ _
theorem nclosure_app_zinner (x : Completion) : app V (app ZINNER x) ≠ app ZINNER x :=
  nclosure_of_not_top_le_top (not_top_le_zinner_top x)
theorem not_top_le_comp_zinner (x : Completion) : ¬ TOP ≤ comp ZINNER x :=
  not_top_le_comp_of_forall not_top_le_app_zinner
theorem nstrict_comp_zinner (x : Completion) : app (comp ZINNER x) BOT ≠ BOT :=
  nstrict_comp_of_forall (fun y => ne_bot_of_app (nstrict_app_zinner y))
theorem nclosure_comp_zinner (x : Completion) : app V (comp ZINNER x) ≠ comp ZINNER x :=
  nclosure_comp_of_forall not_top_le_app_zinner

theorem not_top_le_zspec_top (x : Completion) : ¬ TOP ≤ app (app ZSPEC x) TOP := by
  iterate 6 (apply not_top_le_of_app (x := TOP))
  rw [zspec_at]
  exact not_top_le_pair _ _

theorem not_top_le_app_zspec (x : Completion) : ¬ TOP ≤ app ZSPEC x :=
  not_top_le_of_app (not_top_le_zspec_top x)
theorem nstrict_app_zspec (x : Completion) : app (app ZSPEC x) BOT ≠ BOT := by
  iterate 6 (apply ne_bot_of_app (x := BOT))
  rw [zspec_at]; exact pair_ne_bot _ _
theorem nclosure_app_zspec (x : Completion) : app V (app ZSPEC x) ≠ app ZSPEC x :=
  nclosure_of_not_top_le_top (not_top_le_zspec_top x)
theorem not_top_le_comp_zspec (x : Completion) : ¬ TOP ≤ comp ZSPEC x :=
  not_top_le_comp_of_forall not_top_le_app_zspec
theorem nstrict_comp_zspec (x : Completion) : app (comp ZSPEC x) BOT ≠ BOT :=
  nstrict_comp_of_forall (fun y => ne_bot_of_app (nstrict_app_zspec y))
theorem nclosure_comp_zspec (x : Completion) : app V (comp ZSPEC x) ≠ comp ZSPEC x :=
  nclosure_comp_of_forall not_top_le_app_zspec

theorem not_top_le_zrequest_top (x : Completion) : ¬ TOP ≤ app (app ZREQUEST x) TOP := by
  rw [zrequest_apply]; exact not_top_le_zhit_top _

theorem not_top_le_app_zrequest (x : Completion) : ¬ TOP ≤ app ZREQUEST x := by
  rw [zrequest_apply]; exact not_top_le_app_zhit _
theorem nstrict_app_zrequest (x : Completion) : app (app ZREQUEST x) BOT ≠ BOT := by
  rw [zrequest_apply]; exact nstrict_app_zhit _
theorem nclosure_app_zrequest (x : Completion) : app V (app ZREQUEST x) ≠ app ZREQUEST x := by
  rw [zrequest_apply]; exact nclosure_app_zhit _
theorem not_top_le_comp_zrequest (x : Completion) : ¬ TOP ≤ comp ZREQUEST x :=
  not_top_le_comp_of_forall not_top_le_app_zrequest
theorem nstrict_comp_zrequest (x : Completion) : app (comp ZREQUEST x) BOT ≠ BOT :=
  nstrict_comp_of_forall (fun y => ne_bot_of_app (nstrict_app_zrequest y))
theorem nclosure_comp_zrequest (x : Completion) : app V (comp ZREQUEST x) ≠ comp ZREQUEST x :=
  nclosure_comp_of_forall not_top_le_app_zrequest

theorem not_top_le_zinv_top (x : Completion) : ¬ TOP ≤ app (app ZINV x) TOP := by
  iterate 3 (apply not_top_le_of_app (x := TOP))
  rw [zinv_at]
  exact not_top_le_pair _ _

theorem not_top_le_app_zinv (x : Completion) : ¬ TOP ≤ app ZINV x :=
  not_top_le_of_app (not_top_le_zinv_top x)
theorem nstrict_app_zinv (x : Completion) : app (app ZINV x) BOT ≠ BOT := by
  iterate 3 (apply ne_bot_of_app (x := BOT))
  rw [zinv_at]; exact pair_ne_bot _ _
theorem nclosure_app_zinv (x : Completion) : app V (app ZINV x) ≠ app ZINV x :=
  nclosure_of_not_top_le_top (not_top_le_zinv_top x)
theorem not_top_le_comp_zinv (x : Completion) : ¬ TOP ≤ comp ZINV x :=
  not_top_le_comp_of_forall not_top_le_app_zinv
theorem nstrict_comp_zinv (x : Completion) : app (comp ZINV x) BOT ≠ BOT :=
  nstrict_comp_of_forall (fun y => ne_bot_of_app (nstrict_app_zinv y))
theorem nclosure_comp_zinv (x : Completion) : app V (comp ZINV x) ≠ comp ZINV x :=
  nclosure_comp_of_forall not_top_le_app_zinv

theorem not_top_le_zpre_top (x : Completion) : ¬ TOP ≤ app (app ZPRE x) TOP := by
  apply not_top_le_of_app (x := TOP)
  rw [zpre_apply, subs_apply, Completion.comp_apply]
  exact not_top_le_pair _ _

theorem not_top_le_app_zpre (x : Completion) : ¬ TOP ≤ app ZPRE x :=
  not_top_le_of_app (not_top_le_zpre_top x)
theorem nstrict_app_zpre (x : Completion) : app (app ZPRE x) BOT ≠ BOT := by
  apply ne_bot_of_app (x := BOT)
  rw [zpre_apply, subs_apply, Completion.comp_apply]
  exact pair_ne_bot _ _
theorem nclosure_app_zpre (x : Completion) : app V (app ZPRE x) ≠ app ZPRE x :=
  nclosure_of_not_top_le_top (not_top_le_zpre_top x)
theorem not_top_le_comp_zpre (x : Completion) : ¬ TOP ≤ comp ZPRE x :=
  not_top_le_comp_of_forall not_top_le_app_zpre
theorem nstrict_comp_zpre (x : Completion) : app (comp ZPRE x) BOT ≠ BOT :=
  nstrict_comp_of_forall (fun y => ne_bot_of_app (nstrict_app_zpre y))
theorem nclosure_comp_zpre (x : Completion) : app V (comp ZPRE x) ≠ comp ZPRE x :=
  nclosure_comp_of_forall not_top_le_app_zpre

theorem not_top_le_zpost_top (x : Completion) : ¬ TOP ≤ app (app ZPOST x) TOP := by
  apply not_top_le_of_app (x := TOP)
  rw [zpost_apply, subs_apply, Completion.comp_apply]
  exact not_top_le_pair _ _

theorem not_top_le_app_zpost (x : Completion) : ¬ TOP ≤ app ZPOST x :=
  not_top_le_of_app (not_top_le_zpost_top x)
theorem nstrict_app_zpost (x : Completion) : app (app ZPOST x) BOT ≠ BOT := by
  apply ne_bot_of_app (x := BOT)
  rw [zpost_apply, subs_apply, Completion.comp_apply]
  exact pair_ne_bot _ _
theorem nclosure_app_zpost (x : Completion) : app V (app ZPOST x) ≠ app ZPOST x :=
  nclosure_of_not_top_le_top (not_top_le_zpost_top x)
theorem not_top_le_comp_zpost (x : Completion) : ¬ TOP ≤ comp ZPOST x :=
  not_top_le_comp_of_forall not_top_le_app_zpost
theorem nstrict_comp_zpost (x : Completion) : app (comp ZPOST x) BOT ≠ BOT :=
  nstrict_comp_of_forall (fun y => ne_bot_of_app (nstrict_app_zpost y))
theorem nclosure_comp_zpost (x : Completion) : app V (comp ZPOST x) ≠ comp ZPOST x :=
  nclosure_comp_of_forall not_top_le_app_zpost

/-! ## Determinism and pairwise separations for Z* nullaries -/

private theorem det_comp {f g : Completion} (hf : Deterministic f) (hg : Deterministic g) :
    Deterministic (comp f g) :=
  deterministic_app (deterministic_app (deterministic_of_isNormal (isNormal_of_isNormalOp isNormalOp_b)) hf) hg

private theorem det_b : Deterministic B := deterministic_of_isNormal (isNormal_of_isNormalOp isNormalOp_b)
private theorem det_c : Deterministic C := deterministic_of_isNormal (isNormal_of_isNormalOp isNormalOp_c)
private theorem det_i : Deterministic I := deterministic_of_isNormal (isNormal_of_isNormalOp isNormalOp_identity)
private theorem det_f : Deterministic F := by
  have hf : F = app K I := by
    rw [Completion.app_embed]
    rfl
  rw [hf]
  exact deterministic_app deterministic_k det_i
private theorem det_ci : Deterministic CI := deterministic_of_isNormal (isNormal_of_isNormalOp isNormalOp_box)
private theorem det_cb : Deterministic CB := deterministic_of_isNormal (isNormal_of_isNormalOp isNormalOp_cb)
private theorem det_pair : Deterministic PAIR := deterministic_of_isNormal (isNormal_of_isNormalOp isNormalOp_pair)

private theorem det_w : Deterministic (Completion.embed (Algebra.denote Term.w : Behavior)) :=
  deterministic_of_isNormal (isNormal_of_isNormalOp isNormalOp_w)

private theorem det_y : Deterministic Y := by
  have hy : Y = app (comp (app S I) (app (Completion.embed (Algebra.denote Term.w : Behavior)) I))
      (comp (app S I) (app (Completion.embed (Algebra.denote Term.w : Behavior)) I)) := by
    have h1 := congrArg Completion.embed Behavior.leastFixedPoint_eq_turing
    simpa only [Completion.app_embed, Completed.comp_embed] using h1
  rw [hy]
  have hw := det_comp (deterministic_app deterministic_s det_i) (deterministic_app det_w det_i)
  exact deterministic_app hw hw

private theorem det_zhd : Deterministic ZHD := deterministic_app det_ci deterministic_k
private theorem det_ztl : Deterministic ZTL := deterministic_app det_ci det_f
private theorem det_zunc : Deterministic ZUNC :=
  det_comp det_c (deterministic_app (deterministic_app det_c (det_comp det_b det_b)) det_pair)
private theorem det_zpush : Deterministic ZPUSH :=
  det_comp deterministic_s (deterministic_app det_b det_pair)
private theorem det_zeq : Deterministic ZEQ :=
  det_comp (deterministic_app det_b (deterministic_app det_b deterministic_k)) det_zpush
private theorem det_zdeny : Deterministic ZDENY :=
  det_comp (deterministic_app det_b deterministic_k)
    (det_comp (deterministic_app det_b deterministic_k) det_zunc)
private theorem det_zneg : Deterministic ZNEG :=
  det_comp det_zdeny (deterministic_app det_cb det_ztl)
private theorem det_zimp : Deterministic ZIMP :=
  det_comp (deterministic_app det_b det_zneg)
    (det_comp (deterministic_app det_cb det_zneg) det_zpush)
private theorem det_zall : Deterministic ZALL := det_comp det_zdeny det_zneg
private theorem det_zzero : Deterministic ZZERO :=
  deterministic_app
    (deterministic_app det_zeq
      (deterministic_app (deterministic_app deterministic_s (det_comp det_zhd det_ztl)) det_zhd))
    (deterministic_app deterministic_k deterministic_bot)
private theorem det_zinner : Deterministic ZINNER :=
  det_comp det_zall
    (deterministic_app (deterministic_app det_c
      (det_comp det_zimp (deterministic_app det_cb
        (deterministic_app (deterministic_app det_zpush det_zhd)
          (det_comp (det_comp det_ztl det_ztl) det_ztl))))) det_zzero)
private theorem det_zleft : Deterministic ZLEFT := det_comp det_zhd det_zhd
private theorem det_zright : Deterministic ZRIGHT := det_comp det_ztl det_zhd

theorem deterministic_zspec : Deterministic ZSPEC :=
  det_comp det_zall
    (deterministic_app
      (deterministic_app deterministic_s
        (det_comp det_zpush (det_comp (deterministic_app det_zimp det_zzero) det_zinner)))
      (deterministic_app (deterministic_app det_c (det_comp det_zimp det_zinner)) det_zzero))

theorem deterministic_zinv : Deterministic ZINV :=
  det_comp det_zdeny
    (deterministic_app
      (deterministic_app det_c (det_comp det_zpush (deterministic_app det_cb det_zhd)))
      (deterministic_app det_zneg
        (deterministic_app
          (deterministic_app det_zeq
            (deterministic_app (deterministic_app deterministic_s det_ztl)
              (det_comp det_zleft det_zhd)))
          (deterministic_app (deterministic_app deterministic_s det_ztl)
            (det_comp det_zright det_zhd)))))

theorem deterministic_zpre : Deterministic ZPRE :=
  deterministic_app
    (deterministic_app deterministic_s
      (det_comp det_b (det_comp det_zpush deterministic_zinv)))
    (det_comp det_b deterministic_zinv)

theorem finiteDet_zpre : FiniteDet ZPRE := finiteDet_of_deterministic deterministic_zpre

theorem deterministic_zpost : Deterministic ZPOST :=
  det_comp
    (deterministic_app det_cb
      (deterministic_app
        (deterministic_app deterministic_s
          (det_comp det_zeq (det_comp (deterministic_app det_cb det_zleft) det_y)))
        (det_comp (deterministic_app det_cb det_zright) det_y)))
    det_zpush

/-! ## Pairwise separations for the five unseparated Z* nullary pairs -/

private theorem not_le_of_sep {x y : Completion} (h : x ≤ y → TOP ≤ BOT) : ¬ x ≤ y :=
  fun hxy => not_top_le_bot (h hxy)

theorem nless_zimp_zinner : ¬ ZIMP ≤ ZINNER := by
  apply not_le_of_sep; intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : app K TOP ≤ app K TOP)
  have h2 := app_mono (app_mono (app_mono (app_mono (app_mono h1
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  simpa only [zimp_at, pair_k_top, top_apply, zinner_at, pair_bot] using h2

theorem nless_zinner_zimp : ¬ ZINNER ≤ ZIMP := by
  apply not_le_of_sep; intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)
  have h2 := app_mono (app_mono (app_mono (app_mono (app_mono h1
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : app K TOP ≤ app K TOP)
  simpa only [zinner_at, pair_k_top, zimp_at, pair_bot, bot_apply] using h2

theorem nless_zhit_zrequest : ¬ ZHIT ≤ ZREQUEST := by
  intro h
  have h1 := app_mono (app_mono (app_mono h (le_rfl : TOP ≤ TOP)) (le_rfl : BOT ≤ BOT))
    (le_rfl : K ≤ K)
  rw [zhit_at, pair_k, zrequest_apply, zhit_at, pair_k] at h1
  have h2 := app_mono (app_mono (app_mono h1 (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)
  rw [zdeny_at, zdeny_at, top_apply] at h2
  exact not_top_le_zspec_top TOP (le_trans h2 (app_mono le_rfl (le_embed_top _)))

theorem nless_zrequest_zhit : ¬ ZREQUEST ≤ ZHIT := by
  intro h
  have h1 := app_mono (app_mono (app_mono h (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : K ≤ K)
  rw [zrequest_apply, zhit_at, pair_k, zhit_at, pair_k] at h1
  have h2 := app_mono (app_mono (app_mono h1 (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)
  rw [zdeny_at, zdeny_at, bot_apply] at h2
  have hbot : app (app ZSPEC BOT) BOT = BOT :=
    le_antisymm ((app_mono le_rfl (embed_bot_le _)).trans h2) (embed_bot_le _)
  exact nstrict_app_zspec BOT hbot

theorem nless_zspec_zinner : ¬ ZSPEC ≤ ZINNER := by
  apply not_le_of_sep; intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono
    (app_mono h (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : app K TOP ≤ app K TOP)
  have h2 := app_mono (app_mono (app_mono h1 (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  simpa only [zspec_at, pair_k_top, top_apply, zinner_at, pair_bot] using h2

theorem nless_zinner_zspec : ¬ ZINNER ≤ ZSPEC := by
  apply not_le_of_sep; intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono
    (app_mono h (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  have h2 := app_mono (app_mono (app_mono h1 (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : app K TOP ≤ app K TOP)
  simpa only [zinner_at, pair_k_top, zspec_at, pair_bot, bot_apply] using h2

theorem nless_zinv_zinner : ¬ ZINV ≤ ZINNER := by
  apply not_le_of_sep; intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : app K TOP ≤ app K TOP)
  have h2 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h1
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  simpa only [zinv_at, pair_k_top, top_apply, zinner_at, pair_bot] using h2

theorem nless_zinner_zinv : ¬ ZINNER ≤ ZINV := by
  apply not_le_of_sep; intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  have h2 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h1
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : app K TOP ≤ app K TOP)
  simpa only [zinner_at, pair_k_top, zinv_at, pair_bot, bot_apply] using h2

theorem nless_zinv_zspec : ¬ ZINV ≤ ZSPEC := by
  apply not_le_of_sep; intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : app K TOP ≤ app K TOP)
  have h2 := app_mono (app_mono (app_mono h1 (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  simpa only [zinv_at, pair_k_top, top_apply, zspec_at, pair_bot] using h2

theorem nless_zspec_zinv : ¬ ZSPEC ≤ ZINV := by
  apply not_le_of_sep; intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  have h2 := app_mono (app_mono (app_mono h1 (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : app K TOP ≤ app K TOP)
  simpa only [zspec_at, pair_k_top, zinv_at, pair_bot, bot_apply] using h2

theorem tran_zhit_b (p : Completion) : TRAN(app ZHIT p, B) = app ZDENY p := by
  rw [zhit_apply, zdeny_apply]
  exact Completed.tran_subs_pair_comp_k_b (comp K (app ZUNC p)) ZFALSE

theorem tran_zrequest_b (q : Completion) :
    TRAN(app ZREQUEST q, B) = app ZDENY (app ZSPEC q) := by
  rw [zrequest_apply]
  exact tran_zhit_b (app ZSPEC q)

theorem nless_zinv_app_zimp (x : Completion) : ¬ ZINV ≤ app ZIMP x := by
  intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : F ≤ F)
  rw [zinv_at, pair_f, zimp_at, pair_f, zneg_apply, zdeny_apply] at h1
  have h2 := app_mono (app_mono (app_mono h1 (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)
  rw [zneg_at, Completion.comp_apply, Completion.comp_apply, k_apply, k_apply, zunc_at,
    Completion.comp_apply, bot_apply] at h2
  exact not_top_le_bot ((by
    have h3 := app_mono (app_mono h2 (le_rfl : BOT ≤ BOT)) (le_rfl : app K TOP ≤ app K TOP)
    rw [zeq_at, pair_k_top, bot_apply, bot_apply] at h3
    exact h3) : TOP ≤ BOT)

theorem nless_app_zimp_zinv (x : Completion) : ¬ app ZIMP x ≤ ZINV := by
  intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono h
    (le_rfl : TOP ≤ TOP)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : F ≤ F)
  rw [zimp_at, pair_f, zinv_at, pair_f] at h1
  have h2 := app_mono (app_mono (app_mono h1 (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)
  rw [zneg_at, top_apply, zneg_at] at h2
  have h3 := app_mono (app_mono h2 (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  rw [zeq_at, pair_bot, top_apply, top_apply] at h3
  exact not_top_le_bot h3

theorem nless_zeq_app_zinv (x : Completion) : ¬ ZEQ ≤ app ZINV x := by
  intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono h
    (le_rfl : TOP ≤ TOP)) (le_rfl : TOP ≤ TOP)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : F ≤ F)
  rw [zeq_at, pair_f, top_apply, zinv_at, pair_f] at h1
  have h2 := app_mono (app_mono (app_mono (app_mono (app_mono h1
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)
  rw [zneg_at, zeq_at, pair_bot, top_apply, top_apply, top_apply, top_apply, top_apply] at h2
  exact not_top_le_bot h2

theorem nless_app_zinv_zeq (x : Completion) : ¬ app ZINV x ≤ ZEQ := by
  intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono h
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : F ≤ F)
  rw [zinv_at, pair_f, zeq_at, pair_f, bot_apply] at h1
  have h2 := app_mono (app_mono (app_mono (app_mono (app_mono h1
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : app K TOP ≤ app K TOP)
  rw [zneg_at, zeq_at, pair_k_top, bot_apply, bot_apply, bot_apply, bot_apply, bot_apply] at h2
  exact not_top_le_bot h2

theorem nless_zspec_zall_pair : ¬ ZSPEC ≤ app ZALL PAIR := by
  intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono
    (app_mono h (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : F ≤ F)
  rw [zspec_at, pair_f, zall_at, pair_f] at h1
  have h2 := app_mono (app_mono (app_mono (app_mono h1
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : app K TOP ≤ app K TOP)
  rw [zimp_at, pair_k_top, bot_apply, bot_apply, bot_apply, bot_apply] at h2
  exact not_top_le_bot h2

theorem nless_zall_pair_zspec : ¬ app ZALL PAIR ≤ ZSPEC := by
  intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono
    (app_mono h (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : TOP ≤ TOP)) (le_rfl : F ≤ F)
  rw [zall_at, pair_f, zspec_at, pair_f] at h1
  have h2 := app_mono (app_mono (app_mono (app_mono h1
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)
  rw [zimp_at, pair_bot, top_apply, top_apply, top_apply, top_apply] at h2
  exact not_top_le_bot h2

theorem nless_zspec_zdeny_zinv : ¬ ZSPEC ≤ app ZDENY ZINV := by
  intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono
    (app_mono h (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : K ≤ K)
  rw [zspec_at, pair_k, zdeny_at, zinv_at, pair_k, pair_bot] at h1
  have h2 := app_mono (app_mono (app_mono (app_mono h1
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : app K TOP ≤ app K TOP)
  rw [zimp_at, pair_k_top, bot_apply, bot_apply, bot_apply, bot_apply] at h2
  exact not_top_le_bot h2

theorem nless_zdeny_zinv_zspec : ¬ app ZDENY ZINV ≤ ZSPEC := by
  intro h
  have h1 := app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono (app_mono
    (app_mono h (le_rfl : TOP ≤ TOP)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)) (le_rfl : app K TOP ≤ app K TOP)) (le_rfl : K ≤ K)
  rw [zdeny_at, zinv_at, pair_k, pair_k_top, zspec_at, pair_k] at h1
  have h2 := app_mono (app_mono (app_mono (app_mono h1
    (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT)) (le_rfl : BOT ≤ BOT))
    (le_rfl : BOT ≤ BOT)
  rw [zimp_at, pair_bot, top_apply, top_apply, top_apply, top_apply] at h2
  exact not_top_le_bot h2

/-! ## Formation closure and direct validity bridges -/

theorem z2_form_all {p : Completion} (hp : Z2FORM p) : Z2FORM (app ZALL p) := by
  rw [zall_apply]
  exact z2_form_deny (z2_form_neg_in hp)

theorem z2_form_imp {p q : Completion} (hp : Z2FORM p) (hq : Z2FORM q) :
    Z2FORM (app (app ZIMP p) q) := by
  rw [zimp_apply]
  exact z2_form_neg_in (z2_form_push hp (z2_form_neg_in hq))

theorem z2_form_hit {p : Completion} (hp : Z2FORM p) : Z2FORM (app ZHIT p) := by
  rw [zhit_apply]
  exact z2_form_push (z2_form_deny hp) (by rw [ZFALSE, zeq_apply]; exact z2_form_atom _ _)

theorem z2_form_inner {q : Completion} (hq : Z2FORM q) : Z2FORM (app ZINNER q) := by
  have hz : app ZINNER q =
      app ZALL (app (app ZIMP (comp q (app (app ZPUSH ZHD) (comp (comp ZTL ZTL) ZTL)))) ZZERO) := by
    rw [ZINNER, Completion.comp_apply, tran_apply, Completion.comp_apply, cb_app_app]
  rw [hz]
  exact z2_form_all (z2_form_imp (z2_form_comp hq) (by rw [ZZERO, zeq_apply]; exact z2_form_atom _ _))

theorem z2_form_spec {q : Completion} (hq : Z2FORM q) : Z2FORM (app ZSPEC q) := by
  have hz : app ZSPEC q =
      app ZALL (app (app ZPUSH (app (app ZIMP ZZERO) (app ZINNER q)))
        (app (app ZIMP (app ZINNER q)) ZZERO)) := by
    rw [ZSPEC, Completion.comp_apply, subs_apply, Completion.comp_apply, Completion.comp_apply,
      tran_apply, Completion.comp_apply]
  rw [hz, zpush_apply]
  have hzz : Z2FORM ZZERO := by rw [ZZERO, zeq_apply]; exact z2_form_atom _ _
  exact z2_form_all (z2_form_push (z2_form_imp hzz (z2_form_inner hq))
    (z2_form_imp (z2_form_inner hq) hzz))

theorem z2_form_request {q : Completion} (hq : Z2FORM q) : Z2FORM (app ZREQUEST q) := by
  rw [zrequest_apply]
  exact z2_form_hit (z2_form_spec hq)

theorem z2_form_inv {p : Completion} (hp : Z2FORM p) : Z2FORM (app ZINV p) := by
  have hz : app ZINV p =
      app ZDENY (app (app ZPUSH (comp p ZHD))
        (app ZNEG (app (app ZEQ SUBS(ZTL, comp ZLEFT ZHD)) SUBS(ZTL, comp ZRIGHT ZHD)))) := by
    rw [ZINV, Completion.comp_apply, tran_apply, Completion.comp_apply, cb_app_app]
  rw [hz, zpush_apply, zeq_apply]
  exact z2_form_deny (z2_form_push (z2_form_comp hp) (z2_form_neg_in (z2_form_atom _ _)))

theorem z2_form_pre {p b : Completion} (hp : Z2FORM p) : Z2FORM (app (app ZPRE p) b) := by
  rw [zpre_apply]
  exact z2_form_push (z2_form_inv hp) (z2_form_comp (z2_form_inv hp))

theorem z2_form_post {p b : Completion} (hp : Z2FORM p) : Z2FORM (app (app ZPOST p) b) := by
  rw [zpost_apply]
  exact z2_form_push hp (z2_form_atom _ _)

theorem z2_valid_neg_false : Z2VALID (app ZNEG ZFALSE) := by
  have hf : Z2FORM ZFALSE := by
    rw [ZFALSE, zeq_apply]
    exact z2_form_atom _ _
  have ht : Z2FORM ZTRUE := by
    rw [ZTRUE, zeq_apply]
    exact z2_form_atom _ _
  have hcomp : comp (comp ZFALSE ZTL) SUBS(comp PAIR ZHD, ZTL) = ZFALSE := by
    apply ext_app; intro e
    rw [Completion.comp_apply, Completion.comp_apply, ZFALSE, zeq_apply, Completion.comp_apply,
      Completion.comp_apply]
    congr 1
    rw [subs_apply, Completion.comp_apply, k_apply, k_apply,
      subs_apply, Completion.comp_apply, k_apply, k_apply]
  have h1 : Z2PROOF SUBS(comp PAIR
      SUBS(comp PAIR (comp ZTRUE ZTL), comp (comp ZFALSE ZTL) SUBS(comp PAIR ZHD, ZTL)), ZFALSE) := by
    rw [hcomp]
    exact z2_right (z2_form_comp ht) hf
  have h2 := z2_deny_intro h1
  rw [← zneg_apply] at h2
  exact z2_valid_proof_in h2

theorem z2_valid_constants_in {x y : Completion} (h : ¬ x ≤ y) :
    Z2VALID (app ZNEG (comp K SUBS(comp PAIR (app K x ⊔ app K y), app K y))) :=
  z2_valid_proof_in (z2_constants_in h)

theorem z2_valid_constants_out {x y : Completion}
    (h : Z2VALID (app ZNEG (comp K SUBS(comp PAIR (app K x ⊔ app K y), app K y)))) : ¬ x ≤ y :=
  z2_constants_out (z2_valid_proof_out h)

theorem z2_valid_neg_nvalid {p : Completion} (h : Z2VALID (app ZNEG p)) : ¬ Z2VALID p := by
  intro hp
  have hf : Z2FORM (comp p ZTL) := z2_form_comp hp.1
  have h1 := z2_deny_elim hf
  rw [← zneg_apply] at h1
  have hcomp : comp (comp p ZTL) SUBS(comp PAIR ZHD, ZTL) = comp p ZTL := by
    apply ext_app; intro e
    rw [Completion.comp_apply, Completion.comp_apply, Completion.comp_apply,
      subs_apply, Completion.comp_apply, ztl_pair]
  rw [hcomp] at h1
  have hv : Z2VALID SUBS(comp PAIR (comp (app ZNEG p) ZTL), comp p ZTL) :=
    z2_valid_push_in (z2_valid_comp h) (z2_valid_comp hp)
  have hfalse : Z2VALID ZFALSE := by
    have hm := z2_modus h1 (by rwa [zhd_push])
    rwa [ztl_push] at hm
  rw [ZFALSE, zeq_apply] at hfalse
  have heq := z2_valid_eq_out hfalse
  have hbt := congrArg (fun u => app u BOT) heq
  rw [k_apply, k_apply] at hbt
  exact top_ne_bot hbt.symm

/-! ## Depth-arity TOP bounds, strictness, and non-strictness ground facts -/

theorem not_top_le_zimp_top2 : ¬ TOP ≤ app (app ZIMP TOP) TOP := not_top_le_zimp_top TOP
theorem not_top_le_zinner_top2 : ¬ TOP ≤ app (app ZINNER TOP) TOP := not_top_le_zinner_top TOP
theorem not_top_le_zspec_top2 : ¬ TOP ≤ app (app ZSPEC TOP) TOP := not_top_le_zspec_top TOP
theorem not_top_le_zrequest_top2 : ¬ TOP ≤ app (app ZREQUEST TOP) TOP := not_top_le_zrequest_top TOP
theorem not_top_le_zinv_top2 : ¬ TOP ≤ app (app ZINV TOP) TOP := not_top_le_zinv_top TOP
theorem not_top_le_zpre_top2 : ¬ TOP ≤ app (app ZPRE TOP) TOP := not_top_le_zpre_top TOP
theorem not_top_le_zpost_top2 : ¬ TOP ≤ app (app ZPOST TOP) TOP := not_top_le_zpost_top TOP

theorem not_top_le_zimp_top3 : ¬ TOP ≤ app (app (app ZIMP TOP) TOP) TOP := by
  iterate 3 (apply not_top_le_of_app (x := TOP))
  rw [zimp_at]; exact not_top_le_pair _ _
theorem not_top_le_zinner_top3 : ¬ TOP ≤ app (app (app ZINNER TOP) TOP) TOP := by
  iterate 8 (apply not_top_le_of_app (x := TOP))
  rw [zinner_at]; exact not_top_le_pair _ _
theorem not_top_le_zspec_top3 : ¬ TOP ≤ app (app (app ZSPEC TOP) TOP) TOP := by
  iterate 5 (apply not_top_le_of_app (x := TOP))
  rw [zspec_at]; exact not_top_le_pair _ _
theorem not_top_le_zinv_top3 : ¬ TOP ≤ app (app (app ZINV TOP) TOP) TOP := by
  iterate 2 (apply not_top_le_of_app (x := TOP))
  rw [zinv_at]; exact not_top_le_pair _ _
theorem not_top_le_zpre_top3 : ¬ TOP ≤ app (app (app ZPRE TOP) TOP) TOP := by
  rw [zpre_apply, subs_apply, Completion.comp_apply]; exact not_top_le_pair _ _
theorem not_top_le_zpost_top3 : ¬ TOP ≤ app (app (app ZPOST TOP) TOP) TOP := by
  rw [zpost_apply, subs_apply, Completion.comp_apply]; exact not_top_le_pair _ _

theorem strict_zhit_top2 : app (app (app ZHIT TOP) TOP) BOT = BOT := by
  rw [zhit_at, pair_bot]
theorem strict_zrequest_top2 : app (app (app ZREQUEST TOP) TOP) BOT = BOT := by
  rw [zrequest_apply, zhit_at, pair_bot]
theorem strict_zpush_top3 : app (app (app (app ZPUSH TOP) TOP) TOP) BOT = BOT := by
  rw [zpush_at, pair_bot]
theorem strict_zpre_top3 : app (app (app (app ZPRE TOP) TOP) TOP) BOT = BOT := by
  rw [zpre_apply, subs_apply, Completion.comp_apply, pair_bot]
theorem strict_zpost_top3 : app (app (app (app ZPOST TOP) TOP) TOP) BOT = BOT := by
  rw [zpost_apply, subs_apply, Completion.comp_apply, pair_bot]
theorem strict_zeq_top4 : app (app (app (app (app ZEQ TOP) TOP) TOP) TOP) BOT = BOT := by
  rw [zeq_at, pair_bot]
theorem strict_zinv_top5 :
    app (app (app (app (app (app ZINV TOP) TOP) TOP) TOP) TOP) BOT = BOT := by
  rw [zinv_at, pair_bot]
theorem strict_zimp_top6 :
    app (app (app (app (app (app (app ZIMP TOP) TOP) TOP) TOP) TOP) TOP) BOT = BOT := by
  rw [zimp_at, pair_bot]
theorem strict_zspec_top8 :
    app (app (app (app (app (app (app (app (app ZSPEC TOP) TOP) TOP) TOP) TOP) TOP) TOP) TOP) BOT = BOT := by
  rw [zspec_at, pair_bot]
theorem strict_zinner_top11 :
    app (app (app (app (app (app (app (app (app (app (app (app ZINNER TOP) TOP) TOP) TOP) TOP) TOP) TOP) TOP) TOP) TOP) TOP) BOT = BOT := by
  rw [zinner_at, pair_bot]

theorem nstrict_zpush_bot2 : app (app (app ZPUSH BOT) BOT) BOT ≠ BOT := by
  rw [zpush_at]; exact pair_ne_bot _ _
theorem nstrict_zpre_bot2 : app (app (app ZPRE BOT) BOT) BOT ≠ BOT := by
  rw [zpre_apply, subs_apply, Completion.comp_apply]; exact pair_ne_bot _ _
theorem nstrict_zpost_bot2 : app (app (app ZPOST BOT) BOT) BOT ≠ BOT := by
  rw [zpost_apply, subs_apply, Completion.comp_apply]; exact pair_ne_bot _ _
theorem nstrict_zeq_bot3 : app (app (app (app ZEQ BOT) BOT) BOT) BOT ≠ BOT := by
  rw [zeq_at]; exact pair_ne_bot _ _
theorem nstrict_zinv_bot4 :
    app (app (app (app (app ZINV BOT) BOT) BOT) BOT) BOT ≠ BOT := by
  rw [zinv_at]; exact pair_ne_bot _ _
theorem nstrict_zimp_bot5 :
    app (app (app (app (app (app ZIMP BOT) BOT) BOT) BOT) BOT) BOT ≠ BOT := by
  rw [zimp_at]; exact pair_ne_bot _ _
theorem nstrict_zspec_bot7 :
    app (app (app (app (app (app (app (app ZSPEC BOT) BOT) BOT) BOT) BOT) BOT) BOT) BOT ≠ BOT := by
  rw [zspec_at]; exact pair_ne_bot _ _
theorem nstrict_zinner_bot10 :
    app (app (app (app (app (app (app (app (app (app (app ZINNER BOT) BOT) BOT) BOT) BOT) BOT) BOT) BOT) BOT) BOT) BOT ≠ BOT := by
  rw [zinner_at]; exact pair_ne_bot _ _

/-- Discharge Z2 order-reflection, formation-closure, and validity-bridge implications. -/
macro "verifyZ2BoundsImpl" : tactic =>
  `(tactic|
    first
    | apply CompletedWorkZ2.z2_form_all; assumption
    | apply CompletedWorkZ2.z2_form_imp <;> assumption
    | apply CompletedWorkZ2.z2_form_hit; assumption
    | apply CompletedWorkZ2.z2_form_inner; assumption
    | apply CompletedWorkZ2.z2_form_spec; assumption
    | apply CompletedWorkZ2.z2_form_request; assumption
    | apply CompletedWorkZ2.z2_form_inv; assumption
    | apply CompletedWorkZ2.z2_form_pre; assumption
    | apply CompletedWorkZ2.z2_form_post; assumption
    | apply CompletedWorkZ2.z2_valid_constants_in; assumption
    | apply CompletedWorkZ2.z2_valid_constants_out; assumption
    | apply CompletedWorkZ2.z2_valid_neg_nvalid; assumption
    | apply CompletedWorkZ2.zpush_le_reflect; assumption
    | apply CompletedWorkZ2.zeq_le_reflect; assumption
    | apply CompletedWorkZ2.zneg_le_reflect; assumption
    | apply CompletedWorkZ2.zimp_le_reflect; assumption
    | apply CompletedWorkZ2.zinv_le_reflect; assumption
    | apply CompletedWorkZ2.zpre_le_reflect; assumption
    | apply CompletedWorkZ2.zpost_le_reflect; assumption
    | apply CompletedWorkZ2.zlow_le_reflect; assumption
    | apply CompletedWorkZ2.zhigh_le_reflect; assumption
    | apply CompletedWorkZ2.zdeny_le_of_zunc_le; assumption
    | apply CompletedWorkZ2.zunc_le_of_zdeny_le; assumption
    | apply CompletedWorkZ2.zall_le_of_zunc_le; assumption
    | apply CompletedWorkZ2.zunc_le_of_zall_le; assumption
    | apply CompletedWorkZ2.zhit_le_of_zunc_le; assumption
    | apply CompletedWorkZ2.zunc_le_of_zhit_le; assumption
    | apply CompletedWorkZ2.zinner_le_of_zunc_le; assumption
    | apply CompletedWorkZ2.zunc_le_of_zinner_le; assumption
    | apply CompletedWorkZ2.zspec_le_of_zunc_le; assumption
    | apply CompletedWorkZ2.zunc_le_of_zspec_le; assumption
    | apply CompletedWorkZ2.zrequest_le_of_zunc_le; assumption
    | apply CompletedWorkZ2.zunc_le_of_zrequest_le; assumption)

/-- Discharge Z2 projection, determinism, separation, and ground bound facts. -/
macro "verifyZ2BoundsFact1" : tactic =>
  `(tactic|
    first
    | exact CompletedWorkZ2.zlow_apply _
    | exact CompletedWorkZ2.zhigh_apply _
    | exact CompletedWorkZ2.zhd_comp_zhit _
    | exact CompletedWorkZ2.ztl_comp_zhit _
    | exact CompletedWorkZ2.zhd_comp_zrequest _
    | exact CompletedWorkZ2.ztl_comp_zrequest _
    | exact CompletedWorkZ2.deterministic_zspec
    | exact CompletedWorkZ2.deterministic_zinv
    | exact CompletedWorkZ2.deterministic_zpre
    | exact CompletedWorkZ2.deterministic_zpost
    | exact CompletedWorkZ2.finiteDet_zpre
    | exact CompletedWorkZ2.nless_zimp_zinner
    | exact CompletedWorkZ2.nless_zinner_zimp
    | exact CompletedWorkZ2.nless_zhit_zrequest
    | exact CompletedWorkZ2.nless_zrequest_zhit
    | exact CompletedWorkZ2.nless_zspec_zinner
    | exact CompletedWorkZ2.nless_zinner_zspec
    | exact CompletedWorkZ2.nless_zinv_zinner
    | exact CompletedWorkZ2.nless_zinner_zinv
    | exact CompletedWorkZ2.nless_zinv_zspec
    | exact CompletedWorkZ2.nless_zspec_zinv
    | exact CompletedWorkZ2.tran_zhit_b _
    | exact CompletedWorkZ2.tran_zrequest_b _
    | exact CompletedWorkZ2.nless_zinv_app_zimp _
    | exact CompletedWorkZ2.nless_app_zimp_zinv _
    | exact CompletedWorkZ2.nless_zeq_app_zinv _
    | exact CompletedWorkZ2.nless_app_zinv_zeq _
    | exact CompletedWorkZ2.nless_zspec_zall_pair
    | exact CompletedWorkZ2.nless_zall_pair_zspec
    | exact CompletedWorkZ2.nless_zspec_zdeny_zinv
    | exact CompletedWorkZ2.nless_zdeny_zinv_zspec
    | exact CompletedWorkZ2.z2_valid_neg_false
    | exact CompletedWorkZ2.not_top_le_zimp_top2
    | exact CompletedWorkZ2.not_top_le_zinner_top2
    | exact CompletedWorkZ2.not_top_le_zspec_top2
    | exact CompletedWorkZ2.not_top_le_zrequest_top2
    | exact CompletedWorkZ2.not_top_le_zinv_top2
    | exact CompletedWorkZ2.not_top_le_zpre_top2
    | exact CompletedWorkZ2.not_top_le_zpost_top2
    | exact CompletedWorkZ2.not_top_le_zimp_top3
    | exact CompletedWorkZ2.not_top_le_zinner_top3
    | exact CompletedWorkZ2.not_top_le_zspec_top3
    | exact CompletedWorkZ2.not_top_le_zinv_top3
    | exact CompletedWorkZ2.not_top_le_zpre_top3
    | exact CompletedWorkZ2.not_top_le_zpost_top3
    | exact CompletedWorkZ2.strict_zhit_top2
    | exact CompletedWorkZ2.strict_zrequest_top2
    | exact CompletedWorkZ2.strict_zpush_top3
    | exact CompletedWorkZ2.strict_zpre_top3
    | exact CompletedWorkZ2.strict_zpost_top3
    | exact CompletedWorkZ2.strict_zeq_top4
    | exact CompletedWorkZ2.strict_zinv_top5
    | exact CompletedWorkZ2.strict_zimp_top6
    | exact CompletedWorkZ2.strict_zspec_top8
    | exact CompletedWorkZ2.strict_zinner_top11
    | exact CompletedWorkZ2.nstrict_zpush_bot2
    | exact CompletedWorkZ2.nstrict_zpre_bot2
    | exact CompletedWorkZ2.nstrict_zpost_bot2
    | exact CompletedWorkZ2.nstrict_zeq_bot3
    | exact CompletedWorkZ2.nstrict_zinv_bot4
    | exact CompletedWorkZ2.nstrict_zimp_bot5
    | exact CompletedWorkZ2.nstrict_zspec_bot7
    | exact CompletedWorkZ2.nstrict_zinner_bot10)

/-- Discharge 1-variable Z2 bounds for ZPUSH, ZEQ, ZIMP, ZHIT, and ZINNER. -/
macro "verifyZ2BoundsFact2" : tactic =>
  `(tactic|
    first
    | exact CompletedWorkZ2.not_top_le_app_zpush _
    | exact CompletedWorkZ2.nstrict_app_zpush _
    | exact CompletedWorkZ2.nclosure_app_zpush _
    | exact CompletedWorkZ2.not_top_le_comp_zpush _
    | exact CompletedWorkZ2.nstrict_comp_zpush _
    | exact CompletedWorkZ2.nclosure_comp_zpush _
    | exact CompletedWorkZ2.not_top_le_zpush_top _
    | exact CompletedWorkZ2.not_top_le_app_zeq _
    | exact CompletedWorkZ2.nstrict_app_zeq _
    | exact CompletedWorkZ2.nclosure_app_zeq _
    | exact CompletedWorkZ2.not_top_le_comp_zeq _
    | exact CompletedWorkZ2.nstrict_comp_zeq _
    | exact CompletedWorkZ2.nclosure_comp_zeq _
    | exact CompletedWorkZ2.not_top_le_zeq_top _
    | exact CompletedWorkZ2.not_top_le_app_zimp _
    | exact CompletedWorkZ2.nstrict_app_zimp _
    | exact CompletedWorkZ2.nclosure_app_zimp _
    | exact CompletedWorkZ2.not_top_le_comp_zimp _
    | exact CompletedWorkZ2.nstrict_comp_zimp _
    | exact CompletedWorkZ2.nclosure_comp_zimp _
    | exact CompletedWorkZ2.not_top_le_zimp_top _
    | exact CompletedWorkZ2.not_top_le_app_zhit _
    | exact CompletedWorkZ2.nstrict_app_zhit _
    | exact CompletedWorkZ2.nclosure_app_zhit _
    | exact CompletedWorkZ2.not_top_le_comp_zhit _
    | exact CompletedWorkZ2.nstrict_comp_zhit _
    | exact CompletedWorkZ2.nclosure_comp_zhit _
    | exact CompletedWorkZ2.not_top_le_zhit_top _
    | exact CompletedWorkZ2.not_top_le_app_zinner _
    | exact CompletedWorkZ2.nstrict_app_zinner _
    | exact CompletedWorkZ2.nclosure_app_zinner _
    | exact CompletedWorkZ2.not_top_le_comp_zinner _
    | exact CompletedWorkZ2.nstrict_comp_zinner _
    | exact CompletedWorkZ2.nclosure_comp_zinner _
    | exact CompletedWorkZ2.not_top_le_zinner_top _)

/-- Discharge 1-variable Z2 bounds for ZSPEC, ZREQUEST, ZINV, ZPRE, and ZPOST. -/
macro "verifyZ2BoundsFact3" : tactic =>
  `(tactic|
    first
    | exact CompletedWorkZ2.not_top_le_app_zspec _
    | exact CompletedWorkZ2.nstrict_app_zspec _
    | exact CompletedWorkZ2.nclosure_app_zspec _
    | exact CompletedWorkZ2.not_top_le_comp_zspec _
    | exact CompletedWorkZ2.nstrict_comp_zspec _
    | exact CompletedWorkZ2.nclosure_comp_zspec _
    | exact CompletedWorkZ2.not_top_le_zspec_top _
    | exact CompletedWorkZ2.not_top_le_app_zrequest _
    | exact CompletedWorkZ2.nstrict_app_zrequest _
    | exact CompletedWorkZ2.nclosure_app_zrequest _
    | exact CompletedWorkZ2.not_top_le_comp_zrequest _
    | exact CompletedWorkZ2.nstrict_comp_zrequest _
    | exact CompletedWorkZ2.nclosure_comp_zrequest _
    | exact CompletedWorkZ2.not_top_le_zrequest_top _
    | exact CompletedWorkZ2.not_top_le_app_zinv _
    | exact CompletedWorkZ2.nstrict_app_zinv _
    | exact CompletedWorkZ2.nclosure_app_zinv _
    | exact CompletedWorkZ2.not_top_le_comp_zinv _
    | exact CompletedWorkZ2.nstrict_comp_zinv _
    | exact CompletedWorkZ2.nclosure_comp_zinv _
    | exact CompletedWorkZ2.not_top_le_zinv_top _
    | exact CompletedWorkZ2.not_top_le_app_zpre _
    | exact CompletedWorkZ2.nstrict_app_zpre _
    | exact CompletedWorkZ2.nclosure_app_zpre _
    | exact CompletedWorkZ2.not_top_le_comp_zpre _
    | exact CompletedWorkZ2.nstrict_comp_zpre _
    | exact CompletedWorkZ2.nclosure_comp_zpre _
    | exact CompletedWorkZ2.not_top_le_zpre_top _
    | exact CompletedWorkZ2.not_top_le_app_zpost _
    | exact CompletedWorkZ2.nstrict_app_zpost _
    | exact CompletedWorkZ2.nclosure_app_zpost _
    | exact CompletedWorkZ2.not_top_le_comp_zpost _
    | exact CompletedWorkZ2.nstrict_comp_zpost _
    | exact CompletedWorkZ2.nclosure_comp_zpost _
    | exact CompletedWorkZ2.not_top_le_zpost_top _)

/-- Discharge unconditional Z2 bound, projection, determinism, and separation facts. -/
macro "verifyZ2BoundsFact" : tactic =>
  `(tactic| first | verifyZ2BoundsFact1 | verifyZ2BoundsFact2 | verifyZ2BoundsFact3)

end Hstar.Pomagma.CompletedWorkZ2
