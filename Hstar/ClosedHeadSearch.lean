module

public import Hstar.GenericABind.Denote
import Hstar.GenericABind.FullAdequacy
import Mathlib.Data.List.Forall2

/-!
# Closed head search

The stack contains only expressions with no free de Bruijn indices.
An exposed lambda receives TOP, and an undersaturated primitive is
supplied with TOP at the end of its stack. A join branches at the head.
-/

@[expose] public section

namespace Hstar.GenericABind.ClosedHead

open Observation (Behavior Code)
open Observation.Behavior

abbrev State := Expr 0 × List (Expr 0)

inductive Step : State → State → Prop where
  | app (f x : Expr 0) (args : List (Expr 0)) : Step (.app f x, args) (f, x :: args)
  | codeApp (f x : Code) (args : List (Expr 0)) : Step (.code (.app f x), args) (.code f, .code x :: args)
  | beta (body : Expr 1) (x : Expr 0) (args : List (Expr 0)) :
      Step (.lam body, x :: args) (body.beta x, args)
  | lambda (body : Expr 1) : Step (.lam body, []) (body.beta (.code .top), [])
  | joinLeft (x y : Expr 0) (args : List (Expr 0)) : Step (.join x y, args) (x, args)
  | joinRight (x y : Expr 0) (args : List (Expr 0)) : Step (.join x y, args) (y, args)
  | top (x : Expr 0) (args : List (Expr 0)) : Step (.code .top, x :: args) (.code .top, args)
  | pad (c : Code) (args : List (Expr 0)) (short : args.length < arity c) :
      Step (.code c, args) (.code c, args ++ [.code .top])
  | s (f g x : Expr 0) (args : List (Expr 0)) :
      Step (.code .s, f :: g :: x :: args) (.app (.app f x) (.app g x), args)
  | k (x y : Expr 0) (args : List (Expr 0)) : Step (.code .k, x :: y :: args) (x, args)
  | i (x : Expr 0) (args : List (Expr 0)) : Step (.code .ident, x :: args) (x, args)
  | b (f g x : Expr 0) (args : List (Expr 0)) :
      Step (.code .compose, f :: g :: x :: args) (.app f (.app g x), args)
  | w (f x : Expr 0) (args : List (Expr 0)) :
      Step (.code .copy, f :: x :: args) (.app (.app f x) x, args)
  | jLeft (x y : Expr 0) (args : List (Expr 0)) : Step (.code .j, x :: y :: args) (x, args)
  | jRight (x y : Expr 0) (args : List (Expr 0)) : Step (.code .j, x :: y :: args) (y, args)

inductive ReachesTop : State → Prop where
  | done : ReachesTop (.code .top, [])
  | step {q q' : State} : Step q q' → ReachesTop q' → ReachesTop q

theorem reachesTop_top (args : List (Expr 0)) : ReachesTop (.code .top, args) := by
  induction args with
  | nil => exact .done
  | cons x xs ih => exact .step (.top x xs) ih

/-- The lambda machine can introduce rigid names. In the closed machine
these names are TOP. Both sides have the same scoped syntax otherwise. -/
inductive Rounds : {n : Nat} → Expr n → Expr n → Prop where
  | code {n : Nat} (c : Code) : Rounds (.code c : Expr n) (.code c)
  | rigid {n : Nat} (a : Nat) : Rounds (.atom (.rigid a) : Expr n) (.code .top)
  | var {n : Nat} (i : Fin n) : Rounds (.var i) (.var i)
  | app {n : Nat} {f g x y : Expr n} : Rounds f g → Rounds x y → Rounds (.app f x) (.app g y)
  | join {n : Nat} {f g x y : Expr n} : Rounds f g → Rounds x y → Rounds (.join f x) (.join g y)
  | lam {n : Nat} {b c : Expr (n + 1)} : Rounds b c → Rounds (.lam b) (.lam c)

theorem Rounds.nameBound {n : Nat} {t u : Expr n} (h : Rounds t u) : u.nameBound = 0 := by
  induction h <;> simp [Expr.nameBound, *]

theorem Rounds.rename {n m : Nat} {t u : Expr n} (h : Rounds t u) (ρ : Fin n → Fin m) :
    Rounds (t.rename ρ) (u.rename ρ) := by
  induction h generalizing m with
  | code c => exact .code c
  | rigid a => exact .rigid a
  | var i => exact .var (ρ i)
  | app _ _ hf hx => exact .app (hf ρ) (hx ρ)
  | join _ _ hf hx => exact .join (hf ρ) (hx ρ)
  | lam _ ih => exact .lam (ih (Expr.liftRen ρ))

private theorem Rounds.subst {n m : Nat} {t u : Expr n} (h : Rounds t u)
    {σ τ : Fin n → Expr m} (hargs : ∀ i, Rounds (σ i) (τ i)) :
    Rounds (t.subst σ) (u.subst τ) := by
  induction h generalizing m with
  | code c => exact .code c
  | rigid a => exact .rigid a
  | var i => exact hargs i
  | app _ _ hf hx => exact .app (hf hargs) (hx hargs)
  | join _ _ hf hx => exact .join (hf hargs) (hx hargs)
  | lam _ ih =>
    exact .lam (ih (fun i => Fin.cases (.var 0) (fun j => (hargs j).rename Fin.succ) i))

/-- Project an exposure onto a successful closed path. -/
theorem reachesTop_of_exposes {next last : Nat} {t : Expr 0} {args : List (Expr 0)}
    {head : Head} (run : Exposes next t args last head) :
    ∀ {u ys}, Rounds t u → List.Forall₂ Rounds args ys → ReachesTop (u, ys) := by
  refine Exposes.rec
    (motive_1 := fun _ t args _ _ _ =>
      ∀ {u ys}, Rounds t u → List.Forall₂ Rounds args ys → ReachesTop (u, ys))
    (motive_2 := fun _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ _ ys ht _
    cases ht
    exact reachesTop_top ys
  · intro _ _ _ _ _ ys ht _
    cases ht
    exact reachesTop_top ys
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht with
    | app hf hx => exact .step (.app _ _ _) (ih hf (.cons hx hs))
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    exact .step (.codeApp _ _ _) (ih (.code _) (.cons (.code _) hs))
  · intro _ _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    rcases hs with _ | ⟨hf, _ | ⟨hg, _ | ⟨hx, hs⟩⟩⟩
    exact .step (.s _ _ _ _) (ih (.app (.app hf hx) (.app hg hx)) hs)
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    rcases hs with _ | ⟨hx, _ | ⟨_, hs⟩⟩
    exact .step (.k _ _ _) (ih hx hs)
  · intro _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    rcases hs with _ | ⟨hx, hs⟩
    exact .step (.i _ _) (ih hx hs)
  · intro _ _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    rcases hs with _ | ⟨hf, _ | ⟨hg, _ | ⟨hx, hs⟩⟩⟩
    exact .step (.b _ _ _ _) (ih (.app hf (.app hg hx)) hs)
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    rcases hs with _ | ⟨hf, _ | ⟨hx, hs⟩⟩
    exact .step (.w _ _ _) (ih (.app (.app hf hx) hx) hs)
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    rcases hs with _ | ⟨hx, _ | ⟨_, hs⟩⟩
    exact .step (.jLeft _ _ _) (ih hx hs)
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht
    rcases hs with _ | ⟨_, _ | ⟨hy, hs⟩⟩
    exact .step (.jRight _ _ _) (ih hy hs)
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht with
    | join hx _ => exact .step (.joinLeft _ _ _) (ih hx hs)
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht with
    | join _ hy => exact .step (.joinRight _ _ _) (ih hy hs)
  · intro _ c _ _ _ short _ ih _ ys ht hs
    cases ht
    exact .step (.pad c ys (hs.length_eq ▸ short))
      (ih (.code c) (List.rel_append hs (.cons (.rigid _) .nil)))
  · intro _ _ _ _ _ _ _ ih _ _ ht hs
    cases ht with
    | lam hb =>
      rcases hs with _ | ⟨hx, hs⟩
      exact .step (.beta _ _ _) (ih (hb.subst (fun _ => hx)) hs)
  · intro _ _ _ _ _ ih _ _ ht hs
    cases ht with
    | lam hb =>
      cases hs
      exact .step (.lambda _) (ih (hb.subst (fun _ => .rigid _)) .nil)
  all_goals intros; first | exact True.intro | cases ‹Rounds _ _›

private def State.value (q : State) : Behavior :=
  applyList (q.1.evalClosed (fun _ => ⊥)) (q.2.map (Expr.evalClosed (fun _ => ⊥)))

private theorem Step.sound {q q' : State} (h : Step q q') (hs : q'.value ≠ ⊥) :
    q.value ≠ ⊥ := by
  have nonbot {x y : Behavior} (hle : x ≤ y) (hx : x ≠ ⊥) : y ≠ ⊥ :=
    fun hb => hx ((hle.trans_eq hb).antisymm _root_.bot_le)
  cases h <;> simp only [State.value, Expr.evalClosed, List.map_cons, List.map_nil,
    Expr.denote_code, Expr.denote_app, applyList] at hs ⊢
  case app => exact hs
  case codeApp => exact hs
  case beta =>
    rw [← Expr.denote_beta]
    exact hs
  case lambda =>
    intro hb
    apply hs
    rw [Expr.denote_beta, Expr.denote_code, hb, bot_apply]
  case joinLeft =>
    rw [Expr.denote_join]
    exact nonbot (applyList_mono le_sup_left _) hs
  case joinRight =>
    rw [Expr.denote_join]
    exact nonbot (applyList_mono le_sup_right _) hs
  case top =>
    rwa [show Behavior.app (ofCode .top) _ = ofCode .top from top_apply _]
  case pad =>
    intro hb
    apply hs
    rw [List.map_append, applyList_append, hb]
    simp only [List.map_cons, List.map_nil, applyList, bot_apply]
  case s =>
    rw [show ofCode .s = (Algebra.denote .s : Behavior) from (Behavior.denote_eq .s).symm]
    rwa [show Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) _) _) _ = _
      from Algebra.s_apply (D := Behavior) _ _ _]
  case k =>
    rw [show ofCode .k = (Algebra.denote .k : Behavior) from (Behavior.denote_eq .k).symm]
    rwa [show Behavior.app (Behavior.app (Algebra.denote .k) _) _ = _
      from Algebra.k_apply (D := Behavior) _ _]
  case i => rwa [primitive_i_apply]
  case b => rwa [primitive_b_apply]
  case w => rwa [primitive_w_apply]
  case jLeft =>
    rw [show ofCode .j = (Algebra.denote .j : Behavior) from (Behavior.denote_eq .j).symm, Behavior.j_apply]
    exact nonbot (applyList_mono le_sup_left _) hs
  case jRight =>
    rw [show ofCode .j = (Algebra.denote .j : Behavior) from (Behavior.denote_eq .j).symm, Behavior.j_apply]
    exact nonbot (applyList_mono le_sup_right _) hs

private theorem ReachesTop.sound {q : State} (h : ReachesTop q) : q.value ≠ ⊥ := by
  induction h with
  | done =>
    simpa only [State.value, Expr.evalClosed, Expr.denote_code, List.map_nil, applyList] using
      (show ofCode .top ≠ (⊥ : Behavior) from _root_.top_ne_bot)
  | step h _ ih => exact h.sound ih

/-- A closed term made of lambdas, joins and closed code converges exactly
when the closed head search has a finite path to TOP. -/
theorem converges_iff_reachesTop {t : Expr 0} (ht : Rounds t t) :
    Observes t ↔ ReachesTop (t, []) := by
  constructor
  · rintro ⟨_, _, run⟩
    exact reachesTop_of_exposes run ht .nil
  · intro hr
    exact (extended_adequacy ht.nameBound (fun _ => ⊥)).mpr hr.sound

/-- A closed region that excludes the terminal head certifies divergence. -/
theorem not_reachesTop_of_region {region : State → Prop} {q : State}
    (hterminal : ¬ region (.code .top, []))
    (hstep : ∀ {a b}, region a → Step a b → region b) (hq : region q) : ¬ ReachesTop q := by
  intro h
  induction h with
  | done => exact hterminal hq
  | step h _ ih => exact ih (hstep hq h)

/-- Failure propagates backward when every possible successor fails. -/
theorem not_reachesTop_of_successors {q : State} (hterminal : q ≠ (.code .top, []))
    (hstep : ∀ q', Step q q' → ¬ ReachesTop q') : ¬ ReachesTop q := by
  intro h
  cases h with
  | done => exact hterminal rfl
  | step h success => exact hstep _ h success

theorem code_converges_iff_reachesTop (c : Code) :
    Observation.Converges c ↔ ReachesTop (.code c, []) :=
  (code_converges_iff c 0).symm.trans (converges_iff_reachesTop (.code c))

end Hstar.GenericABind.ClosedHead

namespace Hstar.LambdaKappa

open GenericABind (Atom)
open GenericABind.ClosedHead (Rounds ReachesTop)
open Observation (Behavior Code)

/-- Translate kappa to a lambda whose fresh variable is unused. -/
def toClosedHead {n : Nat} : LambdaKappa n → GenericABind.Expr n
  | .var i => .var i
  | .bot => .code .bot
  | .top => .code .top
  | .app f x => .app f.toClosedHead x.toClosedHead
  | .join x y => .join x.toClosedHead y.toClosedHead
  | .lam b => .lam b.toClosedHead
  | .kon b => .lam (b.toClosedHead.rename Fin.succ)

theorem rounds_toClosedHead {n : Nat} (t : LambdaKappa n) :
    Rounds t.toClosedHead t.toClosedHead := by
  induction t with
  | var => exact .var _
  | bot | top => exact .code _
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hx hy => exact .join hx hy
  | lam _ ih => exact .lam ih
  | kon _ ih => exact .lam (ih.rename Fin.succ)

theorem denote_toClosedHead {n : Nat} (t : LambdaKappa n) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) : t.toClosedHead.denote atoms env = t.denote env := by
  induction t with
  | var => rfl
  | bot =>
    rw [toClosedHead, GenericABind.Expr.denote_code]
    exact Observation.Behavior.denote_bottom.symm
  | top =>
    rw [toClosedHead, GenericABind.Expr.denote_code]
    exact Observation.Behavior.denote_top.symm
  | app _ _ hf hx =>
    rw [toClosedHead, GenericABind.Expr.denote_app, hf, hx]
    rfl
  | join _ _ hx hy =>
    rw [toClosedHead, GenericABind.Expr.denote_join, denote_join, hx, hy]
  | lam _ ih =>
    apply Behavior.ext
    intro x
    rw [toClosedHead, GenericABind.Expr.denote_lam_apply, denote_lam_apply, ih]
  | kon _ ih =>
    apply Behavior.ext
    intro x
    rw [toClosedHead, GenericABind.Expr.denote_lam_apply, denote_kon_apply,
      GenericABind.Expr.denote_rename, ih]
    rfl

theorem compile_converges_iff_reachesTop (t : LambdaKappa 0) :
    Observation.Converges (.ofTerm t.compile) ↔ ReachesTop (t.toClosedHead, []) := by
  rw [← GenericABind.ClosedHead.converges_iff_reachesTop t.rounds_toClosedHead,
    GenericABind.extended_adequacy t.rounds_toClosedHead.nameBound (fun _ => ⊥),
    GenericABind.Expr.evalClosed, denote_toClosedHead, ← denote_compile,
    Observation.Behavior.denote_eq]
  exact Observation.Behavior.converges_iff_ne_bot _

end Hstar.LambdaKappa
