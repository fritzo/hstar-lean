module

public import Hstar.DataConstructors
public import Hstar.LeastFixedPoint
import Hstar.ClosedHeadLoops
import Hstar.GenericABind.FullAdequacy
import Hstar.CombinatorEquations

/-!
# Concrete divergence equations for SK combinators

Closed head loops certify the self-application equations. The two equations
involving Y use its bottom-based unfoldings.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

open GenericABind.ClosedHead

local notation "W" => (Algebra.denote Term.w : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "CI" => (Algebra.denote Term.box : Behavior)
local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "INL" => (Algebra.denote Term.inl : Behavior)
local notation "BOT" => (Bot.bot : Behavior)

private theorem evalClosed_eq_bot_of_loop (t : GenericABind.Expr 0) (ht : Rounds t t)
    (hloop : ReturnsTo t (t, [])) : t.evalClosed (fun _ => BOT) = BOT := by
  by_contra h
  exact not_reachesTop_of_deterministic_loop hloop
    ((converges_iff_reachesTop ht).mp ((GenericABind.extended_adequacy ht.nameBound _).mpr h))

private def triple (t : GenericABind.Expr 0) : GenericABind.Expr 0 := .app (.app t t) t

theorem bot_eq_w_w_w : BOT = app (app W W) W := by
  symm
  have h := evalClosed_eq_bot_of_loop (triple (.code .copy)) (by repeat' constructor)
    (.step (.app _ _ _) (.step (.app _ _ _) (.restart (.w _ _ _))))
  simpa only [triple, GenericABind.Expr.evalClosed, GenericABind.Expr.denote_app,
    GenericABind.Expr.denote_code, primitive_w_eq] using h

theorem bot_eq_subs_w_c_w : BOT = app (app (app S W) C) W := by
  let d : GenericABind.Expr 0 :=
    .lam (.lam (.app (.app (.code .copy) (.var 0)) (.var 1)))
  have hd : d.evalClosed (fun _ => BOT) = app C W := by
    apply ext
    intro x
    apply ext
    intro y
    simp only [d, GenericABind.Expr.evalClosed, GenericABind.Expr.denote_lam_apply,
      GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, primitive_w_eq, tran_apply]
    rfl
  have h := evalClosed_eq_bot_of_loop (triple d) (by repeat' constructor)
    (.step (.app _ _ _) (.step (.app _ _ _) (.step (.beta _ _ _) (.step (.beta _ _ _)
      (.step (.app _ _ _) (.step (.app _ _ _) (.restart (.w _ _ _))))))))
  change app (app (d.evalClosed (fun _ => BOT)) (d.evalClosed (fun _ => BOT)))
    (d.evalClosed (fun _ => BOT)) = BOT at h
  rw [hd, tran_apply] at h
  rw [subs_apply, copy_apply]
  exact h.symm

theorem bot_eq_subs_w_ci_w : BOT = app (app (app S W) CI) W := by
  let d : GenericABind.Expr 0 := .lam (.app (.var 0) (.code .copy))
  have hd : d.evalClosed (fun _ => BOT) = box W := by
    apply ext
    intro x
    simp only [d, GenericABind.Expr.evalClosed, GenericABind.Expr.denote_lam_apply,
      GenericABind.Expr.denote_app, GenericABind.Expr.denote_code, primitive_w_eq, box_apply]
    rfl
  have h := evalClosed_eq_bot_of_loop (triple d) (by repeat' constructor)
    (.step (.app _ _ _) (.step (.app _ _ _) (.step (.beta _ _ _) (.step (.app _ _ _)
      (.step (.beta _ _ _) (.step (.app _ _ _) (.step (.w _ _ _)
        (.step (.app _ _ _) (.step (.app _ _ _) (.restart (.w _ _ _)))))))))))
  change app (app (d.evalClosed (fun _ => BOT)) (d.evalClosed (fun _ => BOT)))
    (d.evalClosed (fun _ => BOT)) = BOT at h
  rw [hd, box_apply, box_apply] at h
  change BOT = app (app (app S W) CI) W
  rw [subs_apply]
  exact h.symm

theorem subs_ci_w_self_eq_bot :
    app (app (app S CI) W) (app (app S CI) W) = BOT := by
  let d : GenericABind.Expr 0 := .lam (.app (.app (.var 0) (.var 0)) (.var 0))
  have hd : d.evalClosed (fun _ => BOT) = app (app S CI) W := by
    apply ext
    intro x
    simp only [d, GenericABind.Expr.evalClosed, GenericABind.Expr.denote_lam_apply,
      GenericABind.Expr.denote_app, subs_apply]
    change app (app x x) x = app (box x) (app W x)
    rw [box_apply, copy_apply]
  have h := evalClosed_eq_bot_of_loop (.app d d) (by repeat' constructor)
    (.step (.app _ _ _) (.step (.beta _ _ _) (.restart (.app _ _ _))))
  change app (d.evalClosed (fun _ => BOT)) (d.evalClosed (fun _ => BOT)) = BOT at h
  rwa [hd] at h

section

open Observation (Code Within)

private def delayedDiagonal : Code := .app (.app .s .ident) (.app .compose .k)

/-- Each delay inserts a discarded argument after the first argument. -/
private def delayDiagonal : Nat → Code
  | 0 => delayedDiagonal
  | n + 1 => .app (.app .compose .k) (delayDiagonal n)

private theorem delayDiagonal_not_within (fuel : Nat) :
    ∀ n m args, ¬ Within fuel (.app (delayDiagonal n) (delayDiagonal m)) args := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro n m args h
    cases n with
    | zero =>
      change Within fuel (.app (.app (.app .s .ident) (.app .compose .k))
        (delayDiagonal m)) args at h
      cases h with | app h =>
      cases h with | app h =>
      cases h with | app h =>
      cases h with | s h =>
      cases h with | app h =>
      cases h with | app h =>
      cases h with | i h =>
      have hh : Within _ (.app (delayDiagonal m) (delayDiagonal (m + 1))) args := .app h
      exact ih _ (by omega) m (m + 1) args hh
    | succ n =>
      change Within fuel (.app (.app (.app .compose .k) (delayDiagonal n))
        (delayDiagonal m)) args at h
      cases h with | app h =>
      cases h with | app h =>
      cases h with | app h =>
      cases h with | b h =>
      cases h with | app h =>
      cases args with
      | nil => cases h
      | cons _ args =>
        cases h with | k h =>
        exact ih _ (by omega) n m args h

theorem copy_subs_identity_b_k_eq_bot :
    app (app W I) (app (app S I) (app B K)) = BOT := by
  have hd : ofCode delayedDiagonal = app (app S I) (app B K) := by
    change app (app (ofCode .s) (ofCode .ident)) (app (ofCode .compose) (ofCode .k)) = _
    rw [primitive_i_eq, primitive_b_eq]
    rfl
  rw [copy_apply, identity_apply, ← hd]
  change ofCode (.app delayedDiagonal delayedDiagonal) = BOT
  apply sound
  refine (Observation.equiv_bot_iff _).mpr ?_
  rintro ⟨_, h⟩
  obtain ⟨fuel, hfuel⟩ := h.bounded
  exact delayDiagonal_not_within fuel 0 0 _ hfuel

end

private theorem fixed_box_self_eq_bot : app (fixed CI) (fixed CI) = BOT := by
  apply le_antisymm _ _root_.bot_le
  apply (fixed_app_le_iff_unfold CI _ _).mpr
  intro n
  induction n with
  | zero => simp only [unfold, bot_apply, le_rfl]
  | succ n ih =>
    change app (box (unfold CI n)) (fixed CI) ≤ BOT
    rw [box_apply]
    conv_lhs => rw [fixed_unfold CI]
    change app (box (fixed CI)) (unfold CI n) ≤ BOT
    rw [box_apply]
    exact ih

theorem bot_eq_subs_w_y_ci : BOT = app (app (app S W) Y) CI := by
  rw [subs_apply, copy_apply, leastFixedPoint_apply]
  change BOT = app (box (fixed CI)) (fixed CI)
  rw [box_apply, fixed_box_self_eq_bot]

private theorem inl_apply_left (x y : Behavior) : app (inl x) y = app K (app y x) := by
  apply ext
  intro z
  rw [inl_apply, k_apply]

private theorem fixed_inl_self_eq_bot : app (fixed INL) (fixed INL) = BOT := by
  apply le_antisymm _ _root_.bot_le
  apply (fixed_app_le_iff_unfold INL _ _).mpr
  intro n
  induction n with
  | zero => simp only [unfold, bot_apply, le_rfl]
  | succ n ih =>
    change app (inl (unfold INL n)) (fixed INL) ≤ BOT
    rw [inl_apply_left]
    have he : fixed INL = inl (fixed INL) := fixed_unfold INL
    have h : app (fixed INL) (unfold INL n) = app K (app (unfold INL n) (fixed INL)) :=
      (congrArg (app · (unfold INL n)) he).trans (inl_apply_left _ _)
    rw [h]
    exact (app_mono le_rfl ((app_mono le_rfl ih).trans_eq k_bot)).trans_eq k_bot

theorem bot_eq_subs_w_y_inl : BOT = app (app (app S W) Y) INL := by
  rw [subs_apply, copy_apply, leastFixedPoint_apply]
  change BOT = app (inl (fixed INL)) (fixed INL)
  rw [inl_apply_left, fixed_inl_self_eq_bot, k_bot]

end Hstar.Observation.Behavior
