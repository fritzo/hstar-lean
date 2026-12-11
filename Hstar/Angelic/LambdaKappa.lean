module

public import Hstar.Angelic.Committor
public import Hstar.Angelic.Memo
public import Hstar.LambdaSubstitution
import Hstar.CostDemand

/-!
# Angelic operational adequacy for lambda-kappa terms

This module bridges stochastic angelic head search (`Hstar.Angelic`) from SKJ
combinator stacks to scoped `LambdaKappa` terms (`ABS`/`KON`/`VAR`/`APP`/`JOIN`),
and proves that eager affine normalization and the unused-variable binder `KON`
preserve angelic may-convergence and never certify false `BOT` rejections.
-/

@[expose] public section

namespace Hstar.Angelic

open Observation
open Hstar.LambdaKappa

/-- A closed lambda-kappa head and its unevaluated argument stack. -/
abbrev LKConfig := LambdaKappa 0 × List (LambdaKappa 0)

/-- One head inspection of a closed lambda-kappa configuration.
Application pushes onto the stack; `lam` performs beta substitution; `kon`
discards its argument without evaluating it; `join` branches angelically. -/
def lkHeadStep : LKConfig → Step LKConfig
  | (.top, _) => .accept
  | (.bot, _) => .reject
  | (.app f x, args) => .forced (f, x :: args)
  | (.join l r, args) => .branch (l, args) (r, args)
  | (.lam body, x :: args) => .forced (body.substZero x, args)
  | (.kon body, _ :: args) => .forced (body, args)
  | (.lam _, []) => .reject
  | (.kon _, []) => .reject

/-- Append `LambdaKappa 0` arguments to the end of the stack. -/
def lkExtend (c : LKConfig) (args : List (LambdaKappa 0)) : LKConfig :=
  (c.1, c.2 ++ args)

/-- Check whether a lambda-kappa term is syntactically `BOT`. -/
def isBot {n : Nat} : LambdaKappa n → Bool
  | .bot => true
  | _ => false

/-- On-demand lambda-kappa observation machine: supplies `TOP` whenever a
binder (`lam` or `kon`) needs an argument, while rejecting at `BOT`. -/
def lkProbeStep (c : LKConfig) : Step LKConfig :=
  match lkHeadStep c with
  | .reject => if isBot c.1 then .reject else .forced (lkExtend c [.top])
  | other => other

/-- Inductive may-convergence for the lambda-kappa head machine. -/
inductive LKSucceeds : LambdaKappa 0 → List (LambdaKappa 0) → Prop where
  | top (args : List (LambdaKappa 0)) : LKSucceeds .top args
  | app {f x : LambdaKappa 0} {args : List (LambdaKappa 0)} :
      LKSucceeds f (x :: args) → LKSucceeds (.app f x) args
  | lam {body : LambdaKappa 1} {x : LambdaKappa 0} {args : List (LambdaKappa 0)} :
      LKSucceeds (body.substZero x) args → LKSucceeds (.lam body) (x :: args)
  | kon {body x : LambdaKappa 0} {args : List (LambdaKappa 0)} :
      LKSucceeds body args → LKSucceeds (.kon body) (x :: args)
  | join_left {l r : LambdaKappa 0} {args : List (LambdaKappa 0)} :
      LKSucceeds l args → LKSucceeds (.join l r) args
  | join_right {l r : LambdaKappa 0} {args : List (LambdaKappa 0)} :
      LKSucceeds r args → LKSucceeds (.join l r) args

/-- Contextual solvability on lambda-kappa stacks: may-convergence after
appending finitely many `TOP` probes. -/
def LKProbe (t : LambdaKappa 0) (args : List (LambdaKappa 0)) : Prop :=
  ∃ k : Nat, LKSucceeds t (args ++ List.replicate k .top)

private theorem lkHeadStep_extend (c : LKConfig) (args : List (LambdaKappa 0)) :
    match lkHeadStep c with
    | .accept => lkHeadStep (lkExtend c args) = .accept
    | .reject => True
    | .forced y => lkHeadStep (lkExtend c args) = .forced (lkExtend y args)
    | .branch l r => lkHeadStep (lkExtend c args) = .branch (lkExtend l args) (lkExtend r args) := by
  rcases c with ⟨t, xs⟩
  cases t with
  | var v => exact Fin.elim0 v
  | bot => trivial
  | top => rfl
  | app f x => rfl
  | join l r => rfl
  | lam body => cases xs <;> trivial
  | kon body => cases xs <;> trivial

private theorem lkSucceeds_of_lkHeadStep {c : LKConfig} :
    match lkHeadStep c with
    | .accept => LKSucceeds c.1 c.2
    | .reject => True
    | .forced y => LKSucceeds y.1 y.2 → LKSucceeds c.1 c.2
    | .branch l r => (LKSucceeds l.1 l.2 ∨ LKSucceeds r.1 r.2) → LKSucceeds c.1 c.2 := by
  rcases c with ⟨t, xs⟩
  cases t with
  | var v => exact Fin.elim0 v
  | bot => trivial
  | top => exact .top xs
  | app f x => exact .app
  | join l r => exact fun h => h.elim .join_left .join_right
  | lam body =>
    cases xs with
    | nil => trivial
    | cons x xs => exact .lam
  | kon body =>
    cases xs with
    | nil => trivial
    | cons x xs => exact .kon

private theorem lkProbeStep_sound (c : LKConfig) :
    match lkProbeStep c with
    | .accept => LKProbe c.1 c.2
    | .reject => True
    | .forced y => LKProbe y.1 y.2 → LKProbe c.1 c.2
    | .branch l r => (LKProbe l.1 l.2 ∨ LKProbe r.1 r.2) → LKProbe c.1 c.2 := by
  have he := lkHeadStep_extend c
  cases hs : lkHeadStep c with
  | accept =>
    simp only [lkProbeStep, hs]
    have h0 := lkSucceeds_of_lkHeadStep (c := c)
    rw [hs] at h0
    exact ⟨0, by simpa using h0⟩
  | reject =>
    cases hb : isBot c.1 with
    | true => simp [lkProbeStep, hs, hb]
    | false =>
      simp only [lkProbeStep, hs, hb, Bool.false_eq_true, ↓reduceIte]
      rintro ⟨k, hk⟩
      exact ⟨k + 1, by simpa [lkExtend, List.replicate_succ, List.append_assoc] using hk⟩
  | forced y =>
    simp only [lkProbeStep, hs]
    rintro ⟨k, hk⟩
    have he' := he (List.replicate k .top)
    rw [hs] at he'
    have h0 := lkSucceeds_of_lkHeadStep (c := lkExtend c (List.replicate k .top))
    rw [he'] at h0
    exact ⟨k, h0 hk⟩
  | branch l r =>
    simp only [lkProbeStep, hs]
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · have he' := he (List.replicate k .top)
      rw [hs] at he'
      have h0 := lkSucceeds_of_lkHeadStep (c := lkExtend c (List.replicate k .top))
      rw [he'] at h0
      exact ⟨k, h0 (Or.inl hk)⟩
    · have he' := he (List.replicate k .top)
      rw [hs] at he'
      have h0 := lkSucceeds_of_lkHeadStep (c := lkExtend c (List.replicate k .top))
      rw [he'] at h0
      exact ⟨k, h0 (Or.inr hk)⟩

theorem Winning.lkProbe {q : Oracle LKConfig} {c : LKConfig} {cost : Nat}
    {ds : List (Bool × ℝ)} (h : Winning lkProbeStep q c cost ds) : LKProbe c.1 c.2 := by
  induction h with
  | @accept x h =>
    have hs := lkProbeStep_sound x; rw [h] at hs; exact hs
  | @forced x y n ds h _ ih =>
    have hs := lkProbeStep_sound x; rw [h] at hs; exact hs ih
  | @left x l r n ds h _ ih =>
    have hs := lkProbeStep_sound x; rw [h] at hs; exact hs (Or.inl ih)
  | @right x l r n ds h _ ih =>
    have hs := lkProbeStep_sound x; rw [h] at hs; exact hs (Or.inr ih)

/-- Bounded may-convergence for the lambda-kappa head machine. -/
private inductive LKWithin : Nat → LambdaKappa 0 → List (LambdaKappa 0) → Prop where
  | top (args : List (LambdaKappa 0)) : LKWithin 1 .top args
  | app {n : Nat} {f x : LambdaKappa 0} {args : List (LambdaKappa 0)} :
      LKWithin n f (x :: args) → LKWithin (n + 1) (.app f x) args
  | lam {n : Nat} {body : LambdaKappa 1} {x : LambdaKappa 0} {args : List (LambdaKappa 0)} :
      LKWithin n (body.substZero x) args → LKWithin (n + 1) (.lam body) (x :: args)
  | kon {n : Nat} {body x : LambdaKappa 0} {args : List (LambdaKappa 0)} :
      LKWithin n body args → LKWithin (n + 1) (.kon body) (x :: args)
  | join_left {n : Nat} {l r : LambdaKappa 0} {args : List (LambdaKappa 0)} :
      LKWithin n l args → LKWithin (n + 1) (.join l r) args
  | join_right {n : Nat} {l r : LambdaKappa 0} {args : List (LambdaKappa 0)} :
      LKWithin n r args → LKWithin (n + 1) (.join l r) args

private theorem lkSucceeds_bounded {t : LambdaKappa 0} {args : List (LambdaKappa 0)}
    (h : LKSucceeds t args) : ∃ n, LKWithin n t args := by
  induction h with
  | top => exact ⟨1, .top _⟩
  | app _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .app hn⟩
  | lam _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .lam hn⟩
  | kon _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .kon hn⟩
  | join_left _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .join_left hn⟩
  | join_right _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .join_right hn⟩

private theorem lkWithin_succ_iff_lkHeadStep (n : Nat) (c : LKConfig) :
    LKWithin (n + 1) c.1 c.2 ↔
      match lkHeadStep c with
      | .accept => n = 0
      | .reject => False
      | .forced y => LKWithin n y.1 y.2
      | .branch l r => LKWithin n l.1 l.2 ∨ LKWithin n r.1 r.2 := by
  rcases c with ⟨t, xs⟩
  cases t with
  | var v => exact Fin.elim0 v
  | bot => constructor <;> intro h <;> cases h
  | top =>
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .top xs
  | app f x => exact ⟨fun h => by cases h; assumption, .app⟩
  | join l r =>
    constructor
    · intro h; cases h with
      | join_left h => exact Or.inl h
      | join_right h => exact Or.inr h
    · exact fun h => h.elim .join_left .join_right
  | lam body =>
    cases xs with
    | nil => constructor <;> intro h <;> cases h
    | cons x xs => exact ⟨fun h => by cases h; assumption, .lam⟩
  | kon body =>
    cases xs with
    | nil => constructor <;> intro h <;> cases h
    | cons x xs => exact ⟨fun h => by cases h; assumption, .kon⟩

private theorem exists_winning_lkProbe_of_within (q : Oracle LKConfig) (c : LKConfig)
    (probes n : Nat) (hw : LKWithin n c.1 (c.2 ++ List.replicate probes .top)) :
    ∃ cost ds, Winning lkProbeStep q c cost ds := by
  cases n with
  | zero => cases hw
  | succ n =>
    have he := lkHeadStep_extend c (List.replicate probes .top)
    have hnext := (lkWithin_succ_iff_lkHeadStep n (lkExtend c (List.replicate probes .top))).mp hw
    cases hs : lkHeadStep c with
    | accept => exact ⟨_, _, .accept (by simp only [lkProbeStep, hs])⟩
    | reject =>
      have hb : isBot c.1 = false := by
        rcases c with ⟨t, args⟩
        cases t <;> simp [isBot]
        cases hw
      cases probes with
      | zero =>
        have hc : lkExtend c (List.replicate 0 .top) = c := by cases c; simp [lkExtend]
        rw [hc, hs] at hnext
        exact False.elim hnext
      | succ probes =>
        have hw' : LKWithin (n + 1) (lkExtend c [.top]).1
            ((lkExtend c [.top]).2 ++ List.replicate probes .top) := by
          simpa [lkExtend, List.replicate_succ, List.append_assoc] using hw
        obtain ⟨_, _, htail⟩ := exists_winning_lkProbe_of_within q (lkExtend c [.top])
          probes (n + 1) hw'
        exact ⟨_, _, .forced (by simp only [lkProbeStep, hs, hb, Bool.false_eq_true, ↓reduceIte]) htail⟩
    | forced y =>
      rw [hs] at he
      rw [he] at hnext
      obtain ⟨_, _, htail⟩ := exists_winning_lkProbe_of_within q y probes n hnext
      exact ⟨_, _, .forced (by simp only [lkProbeStep, hs]) htail⟩
    | branch l r =>
      rw [hs] at he
      rw [he] at hnext
      rcases hnext with hl | hr
      · obtain ⟨_, _, htail⟩ := exists_winning_lkProbe_of_within q l probes n hl
        exact ⟨_, _, .left (r := r) (by simp only [lkProbeStep, hs]) htail⟩
      · obtain ⟨_, _, htail⟩ := exists_winning_lkProbe_of_within q r probes n hr
        exact ⟨_, _, .right (l := l) (by simp only [lkProbeStep, hs]) htail⟩
termination_by n + probes

theorem lkProbe_committor_pos_iff (q : Oracle LKConfig) (hq : q.FullSupport) (c : LKConfig) :
    0 < committor lkProbeStep q c ↔ LKProbe c.1 c.2 := by
  rw [committor_pos_iff]
  constructor
  · rintro ⟨_, hp⟩
    obtain ⟨_, _, _, h⟩ := winning_of_success_pos lkProbeStep q hp
    exact h.lkProbe
  · rintro ⟨probes, hp⟩
    obtain ⟨n, hn⟩ := lkSucceeds_bounded hp
    obtain ⟨cost, _, h⟩ := exists_winning_lkProbe_of_within q c probes n hn
    exact ⟨cost, lt_of_lt_of_le (h.mass_pos hq) (h.mass_le_success le_rfl)⟩

/-! ### Denotational soundness of `LKSucceeds` -/

private def applyBehaviorList (f : Behavior) : List (LambdaKappa 0) → Behavior
  | [] => f
  | x :: xs => applyBehaviorList (Behavior.app f (denote Fin.elim0 x)) xs

private theorem applyBehaviorList_top (args : List (LambdaKappa 0)) :
    applyBehaviorList (⊤ : Behavior) args = ⊤ := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    simp only [applyBehaviorList, Behavior.top_apply]
    exact ih

private theorem applyBehaviorList_bot (args : List (LambdaKappa 0)) :
    applyBehaviorList (⊥ : Behavior) args = ⊥ := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    simp only [applyBehaviorList, Behavior.bot_apply]
    exact ih

private theorem applyBehaviorList_sup (f g : Behavior) (args : List (LambdaKappa 0)) :
    applyBehaviorList (f ⊔ g) args = applyBehaviorList f args ⊔ applyBehaviorList g args := by
  induction args generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [applyBehaviorList, Behavior.sup_app]
    exact ih _ _

private theorem lkSucceeds_denote_ne_bot {t : LambdaKappa 0} {args : List (LambdaKappa 0)}
    (h : LKSucceeds t args) :
    applyBehaviorList (denote Fin.elim0 t) args ≠ ⊥ := by
  induction h with
  | top args =>
    change applyBehaviorList (Algebra.denote .top : Behavior) args ≠ ⊥
    rw [Behavior.denote_top, applyBehaviorList_top]
    exact _root_.top_ne_bot
  | app _ ih => exact ih
  | @lam body x args _ ih =>
    change applyBehaviorList (Behavior.app (denote Fin.elim0 (.lam body))
      (denote Fin.elim0 x)) args ≠ ⊥
    rw [show Behavior.app (denote Fin.elim0 (.lam body)) (denote Fin.elim0 x) =
      denote Fin.elim0 (body.substZero x) from denote_beta Fin.elim0 body x]
    exact ih
  | @kon body x args _ ih =>
    change applyBehaviorList (Behavior.app (denote Fin.elim0 (.kon body))
      (denote Fin.elim0 x)) args ≠ ⊥
    rw [denote_kon_apply]
    exact ih
  | @join_left l r args _ ih =>
    rw [denote_join, applyBehaviorList_sup]
    intro hbot
    exact ih (sup_eq_bot_iff.mp hbot).1
  | @join_right l r args _ ih =>
    rw [denote_join, applyBehaviorList_sup]
    intro hbot
    exact ih (sup_eq_bot_iff.mp hbot).2

theorem lkProbe_denote_ne_bot {t : LambdaKappa 0} (h : LKProbe t []) :
    denote Fin.elim0 t ≠ ⊥ := by
  obtain ⟨k, hk⟩ := h
  intro hbot
  have hne := lkSucceeds_denote_ne_bot hk
  rw [hbot, applyBehaviorList_bot] at hne
  exact hne rfl

/-! ### Denotational completeness via step-indexed simulation -/

private def evalCode {α : Type} (env : α → Code) : Expr α → Code
  | .var a => env a
  | .const t => Code.ofTerm t
  | .app f x => .app (evalCode env f) (evalCode env x)

private theorem evalCode_rename {α β : Type} (f : α → β) (env : β → Code) (e : Expr α) :
    evalCode env (e.rename f) = evalCode (fun a => env (f a)) e := by
  induction e with
  | var => rfl
  | const => rfl
  | app _ _ ihf ihx => simp only [Expr.rename, evalCode, ihf, ihx]

private theorem evalCode_close (e : Expr Empty) :
    evalCode Empty.elim e = Code.ofTerm e.close := by
  induction e with
  | var a => exact Empty.elim a
  | const t => rfl
  | app f x ihf ihx => simp only [evalCode, Expr.close, Expr.eval, Code.ofTerm, ihf, ihx]

private def extendCode {α : Type} (env : α → Code) (x : Code) : Option α → Code
  | none => x
  | some a => env a

private theorem not_within_abstract_nil {α : Type} (env : α → Code) (e : Expr (Option α))
    (n : Nat) : ¬ Within n (evalCode env e.abstract) [] := by
  cases e with
  | var a =>
    cases a with
    | none =>
      intro h
      change Within n (.app (.app .s .k) .k) [] at h
      cases h with | app h => cases h with | app h => cases h
    | some a =>
      intro h
      change Within n (.app .k (env a)) [] at h
      cases h with | app h => cases h
  | const t =>
    intro h
    change Within n (.app .k (Code.ofTerm t)) [] at h
    cases h with | app h => cases h
  | app f g =>
    intro h
    change Within n (.app (.app .s (evalCode env f.abstract)) (evalCode env g.abstract)) [] at h
    cases h with | app h => cases h with | app h => cases h

private theorem costDemand_abstract_app {α : Type} (env : α → Code) (x : Code)
    (e : Expr (Option α)) (n : Nat) :
    CostDemand n (.app (evalCode env e.abstract) x) (evalCode (extendCode env x) e) := by
  induction e generalizing n with
  | var a =>
    cases a with
    | none =>
      apply CostDemand.of_observe
      intro m _ xs ys hs hw
      obtain ⟨k, hk, hw'⟩ := hw.identity_contract
      have hcd := CostDemand.refl m x
      obtain ⟨j, hj, hw''⟩ := hcd.observe_le (Nat.le_of_lt hk) hs hw'
      exact ⟨j, hj.trans (Nat.le_of_lt hk), hw''⟩
    | some a =>
      apply CostDemand.of_observe
      intro m _ xs ys hs hw
      obtain ⟨k, hk, hw'⟩ := (RootStep.k (env a) x).contract hw
      have hcd := CostDemand.refl m (env a)
      obtain ⟨j, hj, hw''⟩ := hcd.observe_le (Nat.le_of_lt hk) hs hw'
      exact ⟨j, hj.trans (Nat.le_of_lt hk), hw''⟩
  | const t =>
    apply CostDemand.of_observe
    intro m _ xs ys hs hw
    obtain ⟨k, hk, hw'⟩ := (RootStep.k (Code.ofTerm t) x).contract hw
    have hcd := CostDemand.refl m (Code.ofTerm t)
    obtain ⟨j, hj, hw''⟩ := hcd.observe_le (Nat.le_of_lt hk) hs hw'
    exact ⟨j, hj.trans (Nat.le_of_lt hk), hw''⟩
  | app f g ihf ihg =>
    apply CostDemand.of_observe
    intro m _ xs ys hs hw
    obtain ⟨k, hk, hw'⟩ :=
      (RootStep.s (evalCode env f.abstract) (evalCode env g.abstract) x).contract hw
    have hcd := (ihf m).app (ihg m)
    obtain ⟨j, hj, hw''⟩ := hcd.observe_le (Nat.le_of_lt hk) hs hw'
    exact ⟨j, hj.trans (Nat.le_of_lt hk), hw''⟩

private theorem within_abstract_apply {α : Type} (env : α → Code) (e : Expr (Option α))
    {k : Nat} {cx : Code} {cs : List Code}
    (hw : Within (k + 1) (evalCode env e.abstract) (cx :: cs)) :
    ∃ m ≤ k, Within m (evalCode (extendCode env cx) e) cs := by
  have happ : Within (k + 2) (.app (evalCode env e.abstract) cx) cs := .app hw
  cases e with
  | var a =>
    cases a with
    | none =>
      obtain ⟨m, hm, hw'⟩ := happ.identity_contract
      -- `S K K x` takes at least 3 head steps (`app, app, app, s, ...`), so we check directly
      cases hw with
      | app hw1 => cases hw1 with
        | app hw2 => cases hw2 with
          | s hw3 => cases hw3 with
            | app hw4 => cases hw4 with
              | app hw5 => cases hw5 with
                | k hw6 => exact ⟨_, by omega, hw6⟩
    | some a =>
      cases hw with
      | app hw1 => cases hw1 with
        | k hw2 => exact ⟨_, by omega, hw2⟩
  | const t =>
    cases hw with
    | app hw1 => cases hw1 with
      | k hw2 => exact ⟨_, by omega, hw2⟩
  | app f g =>
    cases hw with
    | app hw1 => cases hw1 with
      | app hw2 => cases hw2 with
        | s hw3 =>
          rename_i k'
          have hcd := (costDemand_abstract_app env cx f k').app
            (costDemand_abstract_app env cx g k')
          obtain ⟨j, hj, hw4⟩ := hcd.observe (CostDemand.list_refl _ cs) hw3
          exact ⟨j, by omega, hw4⟩

private def LKSim : Nat → Code → LambdaKappa 0 → Prop
  | 0, _, _ => True
  | n + 1, c, t =>
    LKSim n c t ∧
    ∀ cs ts, List.Forall₂ (LKSim n) cs ts → Within (n + 1) c cs → LKSucceeds t ts

private theorem LKSim.down {n : Nat} {c : Code} {t : LambdaKappa 0}
    (h : LKSim (n + 1) c t) : LKSim n c t := h.1

private theorem LKSim.antitone {n m : Nat} {c : Code} {t : LambdaKappa 0}
    (h : LKSim n c t) (hm : m ≤ n) : LKSim m c t := by
  induction n with
  | zero => have : m = 0 := Nat.eq_zero_of_le_zero hm; subst m; trivial
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact h
    · exact ih h.down (Nat.le_of_lt_succ hlt)

private theorem LKSim.observe {n : Nat} {c : Code} {t : LambdaKappa 0}
    (h : LKSim n c t) {cs ts : List _} (hrel : List.Forall₂ (LKSim (n - 1)) cs ts)
    (hw : Within n c cs) : LKSucceeds t ts := by
  cases n with
  | zero => cases hw
  | succ n => exact h.2 cs ts hrel hw

private theorem LKSim.of_observe (n : Nat) (c : Code) (t : LambdaKappa 0)
    (h : ∀ m ≤ n, ∀ cs ts, List.Forall₂ (LKSim (m - 1)) cs ts → Within m c cs →
      LKSucceeds t ts) : LKSim n c t := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih (fun m hm => h m (hm.trans (Nat.le_succ n))), h (n + 1) le_rfl⟩

private theorem LKSim.top (n : Nat) (c : Code) : LKSim n c .top :=
  LKSim.of_observe n c .top (fun _ _ _ ts _ _ => .top ts)

private theorem LKSim.bot (n : Nat) {c : Code} (hc : Behavior.ofCode c = ⊥) :
    LKSim n c .bot := by
  apply LKSim.of_observe
  intro m _ cs _ _ hw
  exfalso
  have hconv : Converges c := ⟨_, hw.succeeds.top_stack⟩
  have heq : Equiv c .bot := Quotient.exact hc
  exact ((equiv_bot_iff c).mp heq) hconv

private theorem LKSim.app {n : Nat} {cf cx : Code} {tf tx : LambdaKappa 0}
    (hf : LKSim n cf tf) (hx : LKSim n cx tx) :
    LKSim n (.app cf cx) (.app tf tx) := by
  apply LKSim.of_observe
  intro m hm cs ts hrel hw
  cases hw with
  | app hw' =>
    rename_i m'
    have hrel' : List.Forall₂ (LKSim (m' - 1)) (cx :: cs) (tx :: ts) :=
      .cons (hx.antitone (by omega)) (hrel.imp fun _ _ h => h.antitone (by omega))
    exact .app ((hf.antitone (by omega)).observe hrel' hw')

private theorem subst_liftSub_substZero {m : Nat} (body : LambdaKappa (m + 1))
    (tEnv : Fin m → LambdaKappa 0) (tx : LambdaKappa 0) :
    (body.subst (liftSub tEnv)).substZero tx = body.subst (Fin.cases tx tEnv) := by
  have hcomp {k l r : Nat} (u : LambdaKappa k) (σ : Fin k → LambdaKappa l)
      (τ : Fin l → LambdaKappa r) :
      (u.subst σ).subst τ = u.subst (fun i => (σ i).subst τ) := by
    induction u generalizing l r with
    | var => rfl
    | bot => rfl
    | top => rfl
    | app f x ihf ihx => simp only [subst, ihf, ihx]
    | join x y ihx ihy => simp only [subst, ihx, ihy]
    | kon b ih => simp only [subst, ih]
    | lam b ih =>
      simp only [subst]
      congr 1
      rw [ih]
      congr 1
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simp only [liftSub, Fin.cases_succ]
      -- rename Fin.succ followed by subst (liftSub τ) = (subst τ) followed by rename Fin.succ
      have hren {a b c : Nat} (v : LambdaKappa a) (ρ : Fin a → Fin b) (μ : Fin b → LambdaKappa c) :
          (v.rename ρ).subst μ = v.subst (fun q => μ (ρ q)) := by
        induction v generalizing b c with
        | var => rfl
        | bot => rfl
        | top => rfl
        | app _ _ ih1 ih2 => simp only [rename, subst, ih1, ih2]
        | join _ _ ih1 ih2 => simp only [rename, subst, ih1, ih2]
        | kon _ ih1 => simp only [rename, subst, ih1]
        | lam _ ih1 =>
          simp only [rename, subst]
          congr 1
          rw [ih1]
          congr 1
          funext q
          refine Fin.cases rfl (fun p => rfl) q
      have hren2 {a b c : Nat} (v : LambdaKappa a) (μ : Fin a → LambdaKappa b) (ρ : Fin b → Fin c) :
          (v.subst μ).rename ρ = v.subst (fun q => (μ q).rename ρ) := by
        induction v generalizing b c with
        | var => rfl
        | bot => rfl
        | top => rfl
        | app _ _ ih1 ih2 => simp only [rename, subst, ih1, ih2]
        | join _ _ ih1 ih2 => simp only [rename, subst, ih1, ih2]
        | kon _ ih1 => simp only [rename, subst, ih1]
        | lam _ ih1 =>
          simp only [rename, subst]
          congr 1
          rw [ih1]
          congr 1
          funext q
          refine Fin.cases rfl (fun p => ?_) q
          simp only [liftSub, Fin.cases_succ]
          have hr {d e f : Nat} (w : LambdaKappa d) (r1 : Fin d → Fin e) (r2 : Fin e → Fin f) :
              (w.rename r1).rename r2 = w.rename (fun z => r2 (r1 z)) := by
            induction w generalizing e f with
            | var => rfl
            | bot => rfl
            | top => rfl
            | app _ _ i1 i2 => simp only [rename, i1, i2]
            | join _ _ i1 i2 => simp only [rename, i1, i2]
            | kon _ i1 => simp only [rename, i1]
            | lam _ i1 =>
              simp only [rename]
              congr 1
              rw [i1]
              congr 1
              funext z
              refine Fin.cases rfl (fun _ => rfl) z
          rw [hr, hr]
          rfl
      rw [hren, hren2]
      rfl
  rw [substZero, hcomp]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [liftSub, Fin.cases_succ]
  -- For closed v : LambdaKappa 0, (v.rename Fin.succ).subst (Fin.cases tx .var) = v
  have hclosed_ren : ∀ {k : Nat} (u : LambdaKappa k) (ρ : Fin k → Fin (k + 1))
      (μ : Fin (k + 1) → LambdaKappa k), (∀ q, μ (ρ q) = .var q) → (u.rename ρ).subst μ = u := by
    intro k u
    induction u with
    | var q => intro ρ μ h; exact h q
    | bot => intro _ _ _; rfl
    | top => intro _ _ _; rfl
    | app _ _ i1 i2 => intro ρ μ h; simp only [rename, subst, i1 ρ μ h, i2 ρ μ h]
    | join _ _ i1 i2 => intro ρ μ h; simp only [rename, subst, i1 ρ μ h, i2 ρ μ h]
    | kon _ i1 => intro ρ μ h; simp only [rename, subst, i1 ρ μ h]
    | lam _ i1 =>
      intro ρ μ h
      simp only [rename, subst]
      congr 1
      apply i1 (liftRen ρ) (liftSub μ)
      intro q
      refine Fin.cases rfl (fun p => ?_) q
      simp [liftRen, liftSub, h p, rename]
  exact hclosed_ren (tEnv j) Fin.succ (Fin.cases tx .var) (fun q => Fin.elim0 q)

private theorem lkSim_toExpr {m : Nat} (t : LambdaKappa m) :
    ∀ (n : Nat) (cEnv : Fin m → Code) (tEnv : Fin m → LambdaKappa 0),
      (∀ i, LKSim n (cEnv i) (tEnv i)) →
      LKSim n (evalCode cEnv t.toExpr) (t.subst tEnv) := by
  induction t with
  | var v => intro n cEnv tEnv h; exact h v
  | bot =>
    intro n cEnv tEnv _
    apply LKSim.bot n
    exact (Behavior.denote_eq .bottom).symm.trans Behavior.denote_bottom
  | top => intro n cEnv tEnv _; exact LKSim.top n _
  | app f x ihf ihx =>
    intro n cEnv tEnv h
    exact (ihf n cEnv tEnv h).app (ihx n cEnv tEnv h)
  | join x y ihx ihy =>
    intro n cEnv tEnv h
    apply LKSim.of_observe
    intro k hk cs ts hrel hw
    cases hw with
    | app hw1 => cases hw1 with
      | app hw2 => cases hw2 with
        | j_left hw3 =>
          rename_i k'
          have hrel' : List.Forall₂ (LKSim (k' - 1)) cs ts :=
            hrel.imp fun _ _ hr => hr.antitone (by omega)
          exact .join_left ((ihx k' cEnv tEnv (fun i => (h i).antitone (by omega))).observe hrel' hw3)
        | j_right hw3 =>
          rename_i k'
          have hrel' : List.Forall₂ (LKSim (k' - 1)) cs ts :=
            hrel.imp fun _ _ hr => hr.antitone (by omega)
          exact .join_right ((ihy k' cEnv tEnv (fun i => (h i).antitone (by omega))).observe hrel' hw3)
  | kon b ihb =>
    intro n cEnv tEnv h
    apply LKSim.of_observe
    intro k hk cs ts hrel hw
    cases hw with
    | app hw1 => cases hw1 with
      | @k k' _ _ _ hw2 =>
        cases hrel with
        | cons _ hrel' =>
          have hrel'' : List.Forall₂ (LKSim (k' - 1)) _ _ :=
            hrel'.imp fun _ _ hr => hr.antitone (by omega)
          exact .kon ((ihb k' cEnv tEnv (fun i => (h i).antitone (by omega))).observe hrel'' hw2)
  | lam body ih =>
    intro n cEnv tEnv h
    apply LKSim.of_observe
    intro k hk cs ts hrel hw
    cases k with
    | zero => cases hw
    | succ k' =>
      cases cs with
      | nil => exact False.elim (not_within_abstract_nil cEnv _ _ hw)
      | cons cx cs' =>
        cases hrel with
        | cons hcx hcs' =>
          rename_i tx ts'
          obtain ⟨j, hj, hw'⟩ := within_abstract_apply cEnv _ hw
          rw [evalCode_rename] at hw'
          have henv : (fun a => extendCode cEnv cx (unbind a)) = Fin.cases cx cEnv := by
            funext a
            refine Fin.cases rfl (fun _ => rfl) a
          rw [henv] at hw'
          have hsim_env : ∀ i, LKSim j (Fin.cases cx cEnv i) (Fin.cases tx tEnv i) := by
            intro i
            refine Fin.cases (hcx.antitone hj) (fun p => (h p).antitone (by omega)) i
          have hbody := ih j (Fin.cases cx cEnv) (Fin.cases tx tEnv) hsim_env
          have hts' : List.Forall₂ (LKSim (j - 1)) cs' ts' :=
            hcs'.imp fun _ _ hr => hr.antitone (by omega)
          have hsuc := hbody.observe hts' hw'
          rw [← subst_liftSub_substZero] at hsuc
          exact .lam hsuc

theorem lkProbe_of_denote_ne_bot {t : LambdaKappa 0} (h : denote Fin.elim0 t ≠ ⊥) :
    LKProbe t [] := by
  have hcode : Behavior.ofCode (Code.ofTerm t.compile) ≠ ⊥ := by
    rw [← Behavior.denote_eq, denote_compile]
    exact h
  have hconv : Converges (Code.ofTerm t.compile) := by
    by_contra hc
    exact hcode (Quotient.sound ((equiv_bot_iff _).mpr hc))
  obtain ⟨k, hk⟩ := hconv
  obtain ⟨n, hn⟩ := hk.bounded
  have heval : evalCode Fin.elim0 t.toExpr = Code.ofTerm t.compile := by
    rw [compile, ← evalCode_close, evalCode_rename]
    congr 1
    funext v
    exact Fin.elim0 v
  have hsub : t.subst Fin.elim0 = t := by
    have hgen : ∀ {m : Nat} (u : LambdaKappa m) (μ : Fin m → LambdaKappa m),
        (∀ q, μ q = .var q) → u.subst μ = u := by
      intro m u
      induction u with
      | var q => intro μ h; exact h q
      | bot => intro _ _; rfl
      | top => intro _ _; rfl
      | app _ _ i1 i2 => intro μ h; simp only [subst, i1 μ h, i2 μ h]
      | join _ _ i1 i2 => intro μ h; simp only [subst, i1 μ h, i2 μ h]
      | kon _ i1 => intro μ h; simp only [subst, i1 μ h]
      | lam _ i1 =>
        intro μ h
        simp only [subst]
        congr 1
        apply i1
        intro q
        refine Fin.cases rfl (fun p => ?_) q
        simp [liftSub, h p, rename]
    exact hgen t Fin.elim0 (fun q => Fin.elim0 q)
  have hsim := lkSim_toExpr t n Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  rw [heval, hsub] at hsim
  have htop : ∀ j, List.Forall₂ (LKSim (n - 1)) (List.replicate j .top) (List.replicate j .top) := by
    intro j
    induction j with
    | zero => exact .nil
    | succ j ih => exact .cons (LKSim.top (n - 1) .top) ih
  exact ⟨k, by simpa using hsim.observe (htop k) hn⟩

/-- Angelic operational adequacy for closed lambda-kappa terms: positive
eventual acceptance probability under any full-support oracle is equivalent to
contextual non-bottomness in `H*`. -/
theorem lkProbe_nonbottom_iff (q : Oracle LKConfig) (hq : q.FullSupport) (t : LambdaKappa 0) :
    0 < committor lkProbeStep q (t, []) ↔ denote Fin.elim0 t ≠ ⊥ := by
  rw [lkProbe_committor_pos_iff q hq (t, [])]
  exact ⟨lkProbe_denote_ne_bot, lkProbe_of_denote_ne_bot⟩

/-- Deterministic rejection certificates on `lkProbeStep` never certify false
`BOT` rejections: any refuted closed lambda-kappa term genuinely denotes `⊥`. -/
theorem lkProbe_refutes_bottom {t : LambdaKappa 0} {cost : Nat}
    (h : Refutes lkProbeStep (t, []) cost) :
    denote Fin.elim0 t = ⊥ := by
  by_contra hne
  let q : Oracle LKConfig := ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num⟩
  have hq : q.FullSupport := fun _ => by constructor <;> norm_num [q]
  have hpos := (lkProbe_nonbottom_iff q hq t).mpr hne
  rw [committor_pos_iff] at hpos
  obtain ⟨fuel, hf⟩ := hpos
  rw [h.success_eq_zero q fuel] at hf
  exact lt_irrefl 0 hf

/-! ### Eager affine normalization and `KON` (`AffineStore` bridge) -/

/-- Count syntactic occurrences of variable `v` in a scoped lambda-kappa term. -/
def varCount {n : Nat} : Fin n → LambdaKappa n → Nat
  | v, .var w => if v = w then 1 else 0
  | _, .bot => 0
  | _, .top => 0
  | v, .app f x => varCount v f + varCount v x
  | v, .join x y => varCount v x + varCount v y
  | v, .lam body => varCount v.succ body
  | v, .kon body => varCount v body

/-- One eager affine / `KON` / `BOT` / `TOP` simplification step at the root,
matching `AffineStore`: `KON` discards its argument immediately, affine `lam`
(`varCount 0 body ≤ 1`) contracts eagerly without duplicating its argument, and
`BOT`/`TOP` simplify under application and join. -/
def affineStep {n : Nat} : LambdaKappa n → LambdaKappa n
  | .app (.kon body) _ => body
  | .app (.lam body) arg =>
      if varCount 0 body ≤ 1 then body.substZero arg else .app (.lam body) arg
  | .app .bot _ => .bot
  | .app .top _ => .top
  | .join .bot x => x
  | .join x .bot => x
  | .join .top _ => .top
  | .join _ .top => .top
  | t => t

/-- Bottom-up eager affine normalization pass. -/
def affineNorm {n : Nat} : LambdaKappa n → LambdaKappa n
  | .var v => .var v
  | .bot => .bot
  | .top => .top
  | .app f x => affineStep (.app (affineNorm f) (affineNorm x))
  | .join x y => affineStep (.join (affineNorm x) (affineNorm y))
  | .lam body => .lam (affineNorm body)
  | .kon body => .kon (affineNorm body)

theorem denote_affineStep {n : Nat} (env : Fin n → Behavior) (t : LambdaKappa n) :
    denote env (affineStep t) = denote env t := by
  have hbot : denote env (.bot : LambdaKappa n) = ⊥ := Behavior.denote_bottom
  have htop : denote env (.top : LambdaKappa n) = ⊤ := Behavior.denote_top
  cases t with
  | var | bot | top | lam | kon => rfl
  | app f x =>
    cases f with
    | var | app | join => rfl
    | bot =>
      simp only [affineStep]
      change denote env .bot = Behavior.app (denote env .bot) (denote env x)
      rw [hbot, Behavior.bot_apply]
    | top =>
      simp only [affineStep]
      change denote env .top = Behavior.app (denote env .top) (denote env x)
      rw [htop, Behavior.top_apply]
    | kon body => exact (denote_kon_apply env body (denote env x)).symm
    | lam body =>
      simp only [affineStep]
      split
      · exact (denote_beta env body x).symm
      · rfl
  | join x y =>
    cases x with
    | bot =>
      simp only [affineStep]
      rw [denote_join, hbot, bot_sup_eq]
    | top =>
      cases y <;> (simp only [affineStep]; rw [denote_join, htop, top_sup_eq])
    | var | app | join | lam | kon =>
      cases y with
      | bot =>
        simp only [affineStep]
        rw [denote_join (y := .bot), hbot, sup_bot_eq]
      | top =>
        simp only [affineStep]
        rw [denote_join (y := .top), htop, sup_top_eq]
      | var | app | join | lam | kon => rfl

theorem denote_affineNorm {n : Nat} (env : Fin n → Behavior) (t : LambdaKappa n) :
    denote env (affineNorm t) = denote env t := by
  induction t with
  | var | bot | top => rfl
  | app f x ihf ihx =>
    simp only [affineNorm, denote_affineStep]
    exact congrArg₂ Behavior.app (ihf env) (ihx env)
  | join x y ihx ihy =>
    simp only [affineNorm, denote_affineStep, denote_join, ihx env, ihy env]
  | lam body ih =>
    apply Algebra.ext
    intro x
    change Behavior.app (denote env (.lam (affineNorm body))) x =
      Behavior.app (denote env (.lam body)) x
    rw [denote_lam_apply, denote_lam_apply, ih]
  | kon body ih =>
    apply Algebra.ext
    intro x
    change Behavior.app (denote env (.kon (affineNorm body))) x =
      Behavior.app (denote env (.kon body)) x
    rw [denote_kon_apply, denote_kon_apply, ih]

/-- Eager affine normalization strictly preserves angelic may-convergence
under any full-support oracle. -/
theorem lkProbe_affineNorm_iff (q : Oracle LKConfig) (hq : q.FullSupport) (t : LambdaKappa 0) :
    0 < committor lkProbeStep q (affineNorm t, []) ↔ 0 < committor lkProbeStep q (t, []) := by
  rw [lkProbe_nonbottom_iff q hq, lkProbe_nonbottom_iff q hq, denote_affineNorm]

/-- The unused-variable binder `KON` preserves angelic may-convergence when
applied to any argument (even a divergent or `BOT` argument). -/
theorem lkProbe_kon_app_iff (q : Oracle LKConfig) (hq : q.FullSupport)
    (body arg : LambdaKappa 0) :
    0 < committor lkProbeStep q (.app (.kon body) arg, []) ↔
      0 < committor lkProbeStep q (body, []) := by
  rw [lkProbe_nonbottom_iff q hq, lkProbe_nonbottom_iff q hq]
  change Behavior.app (denote Fin.elim0 (.kon body)) (denote Fin.elim0 arg) ≠ ⊥ ↔ _
  rw [denote_kon_apply]

/-- Eager affine normalization never certifies a false `BOT` rejection. -/
theorem affineNorm_no_false_bot {t : LambdaKappa 0} {cost : Nat}
    (h : Refutes lkProbeStep (affineNorm t, []) cost) :
    denote Fin.elim0 t = ⊥ := by
  rw [← denote_affineNorm Fin.elim0 t]
  exact lkProbe_refutes_bottom h

end Hstar.Angelic
