module

import Hstar.ArityJoin
import Hstar.ExactArityClashes
import Hstar.GenericHeadTests
import Hstar.Head.Specialization
import Hstar.StrictPairCompleteness
import Mathlib.Order.CompleteLattice.Basic
public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedLimits

/-! # A strict program cannot extract identity from the convergence test

A successful head computation of a strict program has to reach its
argument. On the convergence test, any nonempty argument list then
gives bottom or top. Long enough constant functions preserve a successful
observation while ruling out top for a map bounded by identity.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Diagonal

namespace Demand
open Behavior
local notation "ap" => Behavior.app
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "D" => Behavior.div
local notation "TOP" => (Top.top : Behavior)

private def delay (n : ℕ) := (ap Behavior.raise)^[n] I

private theorem id_ne_top : I ≠ TOP := by
  intro h
  have e := Behavior.identity_apply (⊥ : Behavior)
  rw [h,Behavior.top_apply] at e
  exact Behavior.bot_ne_top e.symm

private theorem bounds (n : ℕ) : delay n ≠ ⊥ ∧ delay n ≠ TOP := by
  have e : applyList (delay n) (List.replicate n ⊥) = I :=
    raise_iterate_applyList _ _ _ List.length_replicate
  constructor
  · intro h
    rw [h,applyList_bot] at e
    have d := Behavior.identity_apply TOP
    rw [← e,Behavior.bot_apply] at d
    exact Behavior.bot_ne_top d
  intro h
  rw [h,applyList_top] at e
  exact id_ne_top e.symm

private theorem survives (t : HeadExpr Unit) (m : ℕ)
    (h : t.eval (fun _ => TOP) ≠ ⊥) :
    ∃ n ≥ m, t.eval (fun _ => delay n) ≠ ⊥ := by
  obtain ⟨k,r,w⟩ := t.hasHead_iff_top_ne_bot.mpr h
  suffices ∃ n ≥ m, r.eval (Sum.elim (fun _ => delay n) (fun _ => TOP)) ≠ ⊥ by
    obtain ⟨n,e,u⟩ := this
    refine ⟨n,e,fun d => u ?_⟩
    have v := w.bound (fun _ => delay n)
    rw [d,applyList_bot] at v
    exact le_bot_iff.mp v
  cases r with
  | top => exact ⟨m,le_rfl,Behavior.bot_ne_top.symm⟩
  | var v args =>
    cases v with
    | inr _ =>
      exact ⟨m,le_rfl,fun eq => Behavior.bot_ne_top (eq.symm.trans (applyList_top _))⟩
    | inl _ =>
      refine ⟨args.length + m,Nat.le_add_left _ _,?_⟩
      rw [HeadResult.eval,HeadExpr.evalStack,HeadExpr.eval,Sum.elim_inl,delay,
        raise_iterate_applyList_partial _ _ _ (by simp)]
      exact (bounds _).1

private def env (x y : Behavior) (b : Bool) := if b then x else y

private theorem replay (p : Behavior) (e : ap p D ≠ ⊥) :
    ∃ (n : ℕ) (r : HeadResult Bool), r.eval (env D TOP) ≠ ⊥ ∧
      ∀ d x, r.eval (env d x) ≤ applyList (ap p d) (List.replicate n x) := by
  obtain ⟨f,rfl⟩ := Behavior.ofCode_surjective p
  obtain ⟨d,hd⟩ := Behavior.ofCode_surjective D
  let v : Bool → Code := fun b => if b then d else .top
  let c : HeadExpr Bool := .app (.const f) (.var true)
  have s : Converges (c.instantiate v) := by
    rw [converges_iff_ne_bot,← HeadExpr.eval_instantiate]
    change ap (ofCode f) (ofCode d) ≠ ⊥
    rwa [hd]
  obtain ⟨n,a⟩ := s
  obtain ⟨k,b⟩ := a.bounded
  have u : Within k (c.instantiate v)
      ((List.replicate n (HeadExpr.var false)).map (HeadExpr.instantiate v)) := by
    rw [List.map_replicate]
    exact b
  obtain ⟨r,_,g,l,_⟩ := HeadExposure.replay v k _ _ u
  refine ⟨n,r,?_,?_⟩
  · have he : env D TOP = fun i => ofCode (v i) := by
      funext i
      cases i
      · rfl
      exact hd.symm
    rw [he,HeadResult.eval_instantiate,← converges_iff_ne_bot,converges_applyArgs]
    exact ⟨0,by simpa using l.succeeds⟩
  intro x y
  have z := g.sound (env x y)
  rw [HeadExpr.evalStack,List.map_replicate] at z
  exact z

private theorem survives_at_div (a : HeadExpr Bool) (m : ℕ)
    (h : a.eval (env D TOP) ≠ ⊥) :
    ∃ n ≥ m, a.eval (env D (delay n)) ≠ ⊥ := by
  obtain ⟨d,hd⟩ := Behavior.ofCode_surjective D
  let t := a.subst (fun b => if b then .const d else .var ())
  have e (x : Behavior) : t.eval (fun _ => x) = a.eval (env D x) := by
    dsimp only [t]
    rw [HeadExpr.eval_subst]
    congr 1
    funext b
    cases b
    · rfl
    exact hd
  obtain ⟨n,l,u⟩ := survives t m (by rw [e]; exact h)
  exact ⟨n,l,by rw [← e]; exact u⟩

private theorem no_top (m n : ℕ) (e : m ≤ n) :
    applyList I (List.replicate m (delay n)) ≠ TOP := by
  cases m with
  | zero => exact id_ne_top
  | succ m =>
    rw [List.replicate_succ,applyList,Behavior.identity_apply,delay,
      raise_iterate_applyList_partial _ _ _ (by rw [List.length_replicate]; omega)]
    exact (bounds _).2

theorem strict_div {p : Behavior} (h : ap p ⊥ = ⊥) (u : ap p D ≤ I) :
    ap p D = ⊥ := by
  by_contra live
  obtain ⟨m,r,hr,v⟩ := replay p live
  have z := v ⊥ TOP
  rw [h,applyList_bot] at z
  have b (x : Behavior) := (v D x).trans (applyList_mono u _)
  cases r with
  | top => exact Behavior.bot_ne_top (le_bot_iff.mp z).symm
  | var i args =>
    cases i with
    | false =>
      exact Behavior.bot_ne_top ((le_bot_iff.mp z).symm.trans (applyList_top _))
    | true =>
      cases args with
      | nil =>
        have t : applyList I (List.replicate m I) = I := by
          clear v b
          induction m with
          | zero => rfl
          | succ n ih => rw [List.replicate_succ,applyList,Behavior.identity_apply,ih]
        have w : D ≤ I := (b I).trans_eq t
        have y := Behavior.app_mono w (le_refl I)
        rw [Behavior.div_eq_top_of_ne_bot (show I ≠ ⊥ from (bounds 0).1),Behavior.identity_apply] at y
        exact id_ne_top (top_unique y)
      | cons a args =>
        have q : a.eval (env D TOP) ≠ ⊥ := by
          intro dead
          apply hr
          change applyList (ap D (a.eval _)) _ = _
          rw [dead,Behavior.div_bot,applyList_bot]
        obtain ⟨n,l,g⟩ := survives_at_div a m q
        have e := b (delay n)
        change applyList (ap D (a.eval _)) _ ≤ _ at e
        rw [Behavior.div_eq_top_of_ne_bot g,applyList_top] at e
        exact no_top m n l (top_unique e)

end Demand

local notation "BOT" => embed (⊥ : Behavior)
local notation "DIV" => embed Behavior.div
local notation "I" => embed (Algebra.denote Term.identity)

/-- Even a completed strict program returning a subidentity on DIV has
to return bottom there. -/
theorem strict_div {p : Completion} (h : app p BOT = BOT) (u : app p DIV ≤ I) :
    app p DIV = BOT := by
  refine le_antisymm ?_ (embed_bot_le _)
  rw [app_left]
  refine iSup_le fun b => ?_
  have d := le_bot_iff.mp ((embed_le_iff _ _).mp
    ((embed_app_le b.property (le_refl BOT)).trans_eq h))
  have e := (embed_le_iff _ _).mp ((embed_app_le b.property (le_refl DIV)).trans u)
  rw [Demand.strict_div d e]

end Hstar.Observation.Completion.Diagonal
