module

public import Hstar.LambdaKappa.Eager
import Mathlib.Order.BoundedOrder.Lattice

/-!
# Executable eager binder constructors

Join construction here simplifies extremal constants. Flat storage,
ordering and subsumption are accounted for separately by the local join
rules. These constructors can rebuild either binder without recursion
through application.
-/

@[expose] public section

namespace Hstar.LambdaKappa

open Observation (Behavior)

/-- Fast join rules used when rebuilding the binders. -/
def joinConstants {n : Nat} : LambdaKappa n → LambdaKappa n → LambdaKappa n
  | .bot, b => b
  | a, .bot => a
  | .top, _ | _, .top => .top
  | a, b => .join a b

theorem denote_joinConstants {n : Nat} (env : Fin n → Behavior) (a b : LambdaKappa n) :
    denote env (joinConstants a b) = denote env (.join a b) := by
  have hbot : denote env .bot = ⊥ := Observation.Behavior.denote_bottom
  have htop : denote env .top = Top.top := Observation.Behavior.denote_top
  cases a <;> cases b <;>
    simp only [joinConstants, denote_join, hbot, htop, sup_bot_eq, bot_sup_eq, sup_top_eq,
      top_sup_eq]

/-- Construct a constant binder by distributing it over any materialized
join and absorbing the extremal constants. -/
def eagerKon {n : Nat} : LambdaKappa n → LambdaKappa n
  | .bot => .bot
  | .top => .top
  | .join a b => joinConstants (eagerKon a) (eagerKon b)
  | b => .kon b

theorem denote_eagerKon {n : Nat} (env : Fin n → Behavior) (body : LambdaKappa n) :
    denote env (eagerKon body) = denote env (.kon body) := by
  induction body with
  | bot => exact (EagerStep.konBot (canCopy := fun _ => False)).sound env |>.symm
  | top => exact (EagerStep.konTop (canCopy := fun _ => False)).sound env |>.symm
  | var | app | lam | kon => rfl
  | join a b iha ihb =>
    rw [eagerKon, denote_joinConstants, denote_join, iha env, ihb env, ← denote_join]
    exact ((EagerStep.konJoin (canCopy := fun _ => False) a b).sound env).symm

/-- Construct a lambda. An unused index gives a constant binder. Otherwise
the binder distributes over a join, or eta contracts if the final argument
is the bound variable and the head does not use it. -/
def eagerLam {n : Nat} (body : LambdaKappa (n + 1)) : LambdaKappa n :=
  if varCount 0 body = 0 then eagerKon (dropZero body)
  else
    match body with
    | .join a b => joinConstants (eagerLam a) (eagerLam b)
    | .app f (.var v) => if v = 0 ∧ varCount 0 f = 0 then dropZero f else .lam body
    | _ => .lam body

theorem denote_eagerLam {n : Nat} (env : Fin n → Behavior) (body : LambdaKappa (n + 1)) :
    denote env (eagerLam body) = denote env (.lam body) := by
  by_cases hu : varCount 0 body = 0
  · rw [eagerLam.eq_def, ite_eq_left hu, denote_eagerKon]
    exact ((EagerStep.lamUnused (canCopy := fun _ => False) hu).sound env).symm
  · cases body with
    | join a b =>
      rw [eagerLam.eq_def, ite_eq_right hu, denote_joinConstants, denote_join, denote_eagerLam env a,
        denote_eagerLam env b, ← denote_join]
      exact ((EagerStep.lamJoin (canCopy := fun _ => False) a b).sound env).symm
    | app f a =>
      cases a with
      | var v =>
        rw [eagerLam.eq_def, ite_eq_right hu]
        change denote env (if v = 0 ∧ varCount 0 f = 0 then dropZero f else
          .lam (.app f (.var v))) = _
        by_cases h : v = 0 ∧ varCount 0 f = 0
        · rw [ite_eq_left h]
          obtain ⟨rfl, hf⟩ := h
          exact ((EagerStep.eta (canCopy := fun _ => False) hf).sound env).symm
        · rw [ite_eq_right h]
      | bot | top | app | join | kon | lam => rw [eagerLam.eq_def, ite_eq_right hu]
    | var | bot | top | kon | lam => rw [eagerLam.eq_def, ite_eq_right hu]

/-- Select an application rule at the root and record its certificate. A
successful selection may expose new constructor calls. An empty result
leaves the application suspended or neutral. -/
def eagerAppRoot (copy : {n : Nat} → LambdaKappa n → Bool)
    {n : Nat} (f a : LambdaKappa n) :
    Option { t // EagerStep (fun u => copy u = true) (.app f a) t } :=
  match f with
  | .bot => some ⟨.bot, .appBot a⟩
  | .top => some ⟨.top, .appTop a⟩
  | .kon b => some ⟨b, .appKon b a⟩
  | .join l r =>
    if h : copy a = true ∨ isConst l = true ∨ isConst r = true then
      some ⟨_, .appJoin h⟩
    else none
  | .lam b =>
    if h : varCount 0 b ≤ 1 ∨ copy a = true then
      some ⟨b.substZero a, .beta h⟩
    else
      match b with
      | .kon k => some ⟨_, .betaKon k a⟩
      | .app l r =>
        if hr : varCount 0 r = 0 then some ⟨_, .betaLeft l a hr⟩
        else if hl : varCount 0 l = 0 then some ⟨_, .betaRight r a hl⟩
        else none
      | _ => none
  | .var _ | .app .. => none

theorem eagerAppRoot_sound (copy : {n : Nat} → LambdaKappa n → Bool)
    {n : Nat} (f a : LambdaKappa n) (env : Fin n → Behavior)
    {t : { t // EagerStep (fun u => copy u = true) (.app f a) t }}
    (_h : eagerAppRoot copy f a = some t) :
    denote env (.app f a) = denote env t.val :=
  t.property.sound env

/-- Successful finite bottom-up construction. A selected root rule is
followed by rebuilding its result. A checkpoint is recorded when the
application selector returns no rule. -/
inductive EagerBuild (copy : {n : Nat} → LambdaKappa n → Bool) :
    {n : Nat} → LambdaKappa n → LambdaKappa n → Prop where
  | var {n} (v : Fin n) : EagerBuild copy (.var v) (.var v)
  | bot {n} : EagerBuild copy (.bot : LambdaKappa n) .bot
  | top {n} : EagerBuild copy (.top : LambdaKappa n) .top
  | kon {n} {a b : LambdaKappa n} :
      EagerBuild copy a b → EagerBuild copy (.kon a) (eagerKon b)
  | lam {n} {a b : LambdaKappa (n + 1)} :
      EagerBuild copy a b → EagerBuild copy (.lam a) (eagerLam b)
  | join {n} {a b x y : LambdaKappa n} :
      EagerBuild copy a x → EagerBuild copy b y →
      EagerBuild copy (.join a b) (joinConstants x y)
  | appKeep {n} {f a g b : LambdaKappa n} :
      EagerBuild copy f g → EagerBuild copy a b → eagerAppRoot copy g b = none →
      EagerBuild copy (.app f a) (.app g b)
  | appStep {n} {f a g b out : LambdaKappa n}
      {r : {t // EagerStep (fun u => copy u = true) (.app g b) t}} :
      EagerBuild copy f g → EagerBuild copy a b →
      eagerAppRoot copy g b = some r → EagerBuild copy r.val out →
      EagerBuild copy (.app f a) out

theorem EagerBuild.sound {copy : {n : Nat} → LambdaKappa n → Bool}
    {n : Nat} {a b : LambdaKappa n} (h : EagerBuild copy a b) (env : Fin n → Behavior) :
    denote env a = denote env b := by
  induction h with
  | var | bot | top => rfl
  | kon _ ih =>
    rw [denote_eagerKon]
    apply Observation.Behavior.ext
    intro x
    rw [denote_kon_apply, denote_kon_apply, ih]
  | lam _ ih =>
    rw [denote_eagerLam]
    apply Observation.Behavior.ext
    intro x
    rw [denote_lam_apply, denote_lam_apply, ih]
  | join _ _ iha ihb =>
    rw [denote_joinConstants, denote_join, denote_join, iha, ihb]
  | appKeep _ _ _ ihf iha =>
    exact congrArg₂ Observation.Behavior.app (ihf env) (iha env)
  | appStep _ _ hr _ ihf iha ihr =>
    exact (congrArg₂ Observation.Behavior.app (ihf env) (iha env)).trans
      ((eagerAppRoot_sound _ _ _ env hr).trans (ihr env))

end Hstar.LambdaKappa
