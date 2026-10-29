module

public import Hstar.LambdaKappa

/-!
# Capture-avoiding substitution for finite lambda-kappa terms

The semantic substitution theorem connects source beta reduction to the
already verified SKJ interpretation. Kappa leaves its variable context
unchanged, whereas lambda lifts renamings and substitutions under a binder.
-/

@[expose] public section

namespace Hstar.LambdaKappa

open Observation (Behavior)

def liftRen {n m : Nat} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun v => (ρ v).succ)

def rename {n m : Nat} (ρ : Fin n → Fin m) : LambdaKappa n → LambdaKappa m
  | .var v => .var (ρ v)
  | .bot => .bot
  | .top => .top
  | .app f x => .app (rename ρ f) (rename ρ x)
  | .join x y => .join (rename ρ x) (rename ρ y)
  | .lam body => .lam (rename (liftRen ρ) body)
  | .kon body => .kon (rename ρ body)

theorem denote_rename {n m : Nat} (t : LambdaKappa n) (ρ : Fin n → Fin m)
    (env : Fin m → Behavior) : denote env (t.rename ρ) = denote (fun v => env (ρ v)) t := by
  induction t generalizing m with
  | var => rfl
  | bot => rfl
  | top => rfl
  | app f x ihf ihx => exact congrArg₂ Observation.Behavior.app (ihf _ _) (ihx _ _)
  | join x y ihx ihy =>
    change denote env (.join (x.rename ρ) (y.rename ρ)) = _
    rw [denote_join, denote_join, ihx, ihy]
  | lam body ih =>
    apply Algebra.ext
    intro x
    change Observation.Behavior.app (denote env (.lam (body.rename (liftRen ρ)))) x =
      Observation.Behavior.app (denote (fun v => env (ρ v)) (.lam body)) x
    rw [denote_lam_apply, denote_lam_apply, ih]
    congr 1
    funext v
    refine Fin.cases ?_ (fun v => ?_) v
    · rfl
    · rfl
  | kon body ih =>
    apply Algebra.ext
    intro x
    change Observation.Behavior.app (denote env (.kon (body.rename ρ))) x =
      Observation.Behavior.app (denote (fun v => env (ρ v)) (.kon body)) x
    rw [denote_kon_apply, denote_kon_apply, ih]

def liftSub {n m : Nat} (σ : Fin n → LambdaKappa m) : Fin (n + 1) → LambdaKappa (m + 1) :=
  Fin.cases (.var 0) (fun v => (σ v).rename Fin.succ)

def subst {n m : Nat} (σ : Fin n → LambdaKappa m) : LambdaKappa n → LambdaKappa m
  | .var v => σ v
  | .bot => .bot
  | .top => .top
  | .app f x => .app (subst σ f) (subst σ x)
  | .join x y => .join (subst σ x) (subst σ y)
  | .lam body => .lam (subst (liftSub σ) body)
  | .kon body => .kon (subst σ body)

theorem denote_subst {n m : Nat} (t : LambdaKappa n) (σ : Fin n → LambdaKappa m)
    (env : Fin m → Behavior) :
    denote env (t.subst σ) = denote (fun v => denote env (σ v)) t := by
  induction t generalizing m with
  | var => rfl
  | bot => rfl
  | top => rfl
  | app f x ihf ihx => exact congrArg₂ Observation.Behavior.app (ihf _ _) (ihx _ _)
  | join x y ihx ihy =>
    change denote env (.join (x.subst σ) (y.subst σ)) = _
    rw [denote_join, denote_join, ihx, ihy]
  | lam body ih =>
    apply Algebra.ext
    intro x
    change Observation.Behavior.app (denote env (.lam (body.subst (liftSub σ)))) x =
      Observation.Behavior.app (denote (fun v => denote env (σ v)) (.lam body)) x
    rw [denote_lam_apply, denote_lam_apply, ih]
    congr 1
    funext v
    refine Fin.cases ?_ (fun v => ?_) v
    · rfl
    · exact denote_rename (σ v) Fin.succ (Fin.cases x env)
  | kon body ih =>
    apply Algebra.ext
    intro x
    change Observation.Behavior.app (denote env (.kon (body.subst σ))) x =
      Observation.Behavior.app (denote (fun v => denote env (σ v)) (.kon body)) x
    rw [denote_kon_apply, denote_kon_apply, ih]

/-- Substitute an argument for the newest variable. -/
def substZero {n : Nat} (body : LambdaKappa (n + 1)) (x : LambdaKappa n) : LambdaKappa n :=
  body.subst (Fin.cases x .var)

/-- Source beta computation is sound in the concrete SKJ observations. -/
theorem denote_beta {n : Nat} (env : Fin n → Behavior) (body : LambdaKappa (n + 1))
    (x : LambdaKappa n) :
    denote env (.app (.lam body) x) = denote env (body.substZero x) := by
  change Observation.Behavior.app (denote env (.lam body)) (denote env x) = _
  rw [denote_lam_apply, substZero, denote_subst]
  congr 1
  funext v
  refine Fin.cases ?_ (fun v => ?_) v
  · rfl
  · rfl

/-- Source interpretation is monotone in all free-variable assignments. -/
theorem denote_mono_env {n : Nat} (t : LambdaKappa n) {env env' : Fin n → Behavior}
    (h : ∀ v, env v ≤ env' v) : denote env t ≤ denote env' t := by
  induction t with
  | var v => exact h v
  | bot => exact le_rfl
  | top => exact le_rfl
  | app f x ihf ihx => exact Observation.Behavior.app_mono (ihf h) (ihx h)
  | join x y ihx ihy =>
    rw [denote_join, denote_join]
    exact sup_le_sup (ihx h) (ihy h)
  | lam body ih =>
    apply Algebra.le_of_app_le
    intro x
    change Observation.Behavior.app (denote env (.lam body)) x ≤
      Observation.Behavior.app (denote env' (.lam body)) x
    rw [denote_lam_apply, denote_lam_apply]
    exact ih (fun v => Fin.cases le_rfl (fun i => h i) v)
  | kon body ih =>
    apply Algebra.le_of_app_le
    intro x
    change Observation.Behavior.app (denote env (.kon body)) x ≤
      Observation.Behavior.app (denote env' (.kon body)) x
    rw [denote_kon_apply, denote_kon_apply]
    exact ih h

end Hstar.LambdaKappa
