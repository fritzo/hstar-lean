module

public import Hstar.LambdaKappa.Metadata
public import Hstar.LambdaSubstitution

/-!
# Soundness of eager lambda-kappa rules

These rules act on scoped syntax and preserve the concrete contextual
denotation for every environment. The relation specifies local
transformations with their guards. It does not impose a recursive evaluation
order. Binary join rules express flattening, permutation and pruning of
finite joins.
-/

@[expose] public section

namespace Hstar.LambdaKappa

open Observation (Behavior)
open Observation.Behavior (bot_apply top_apply sup_app app_mono)

private theorem denote_bot {n : Nat} (env : Fin n → Behavior) :
    denote env .bot = ⊥ := Observation.Behavior.denote_bottom

private theorem denote_top {n : Nat} (env : Fin n → Behavior) :
    denote env .top = Top.top := Observation.Behavior.denote_top

private theorem identity_apply (x : Behavior) :
    Behavior.app (denote Fin.elim0 identity) x = x :=
  denote_lam_apply _ _ _

/-- Agreeing on the indices used by a term suffices to interpret it. -/
theorem denote_congr_of_varCount {n : Nat} (t : LambdaKappa n)
    {env env' : Fin n → Behavior} (h : ∀ v, 0 < varCount v t → env v = env' v) :
    denote env t = denote env' t := by
  induction t with
  | var v => exact h v (by simp [varCount])
  | bot | top => rfl
  | app f x ihf ihx =>
    exact congrArg₂ Behavior.app
      (ihf fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_add_right ..)))
      (ihx fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_add_left ..)))
  | join x y ihx ihy =>
    rw [denote_join, denote_join]
    exact congrArg₂ (· ⊔ ·)
      (ihx fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_add_right ..)))
      (ihy fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_add_left ..)))
  | lam body ih =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_lam_apply, denote_lam_apply]
    apply ih
    intro v
    refine Fin.cases (fun _ => rfl) (fun i hi => h i hi) v
  | kon body ih =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_kon_apply, denote_kon_apply]
    exact ih h

theorem denote_substZero_eq {n : Nat} (env : Fin n → Behavior)
    (body : LambdaKappa (n + 1)) (arg : LambdaKappa n) :
    denote env (body.substZero arg) = denote (Fin.cases (denote env arg) env) body :=
  (denote_beta env body arg).symm.trans (denote_lam_apply env body (denote env arg))

/-- Drop a binder from a term that does not use it. The bottom replacement is
irrelevant under the zero-occurrence hypothesis in `denote_dropZero`. -/
def dropZero {n : Nat} (body : LambdaKappa (n + 1)) : LambdaKappa n :=
  body.substZero .bot

theorem denote_dropZero {n : Nat} (env : Fin n → Behavior) (x : Behavior)
    {body : LambdaKappa (n + 1)} (h : varCount 0 body = 0) :
    denote env (dropZero body) = denote (Fin.cases x env) body := by
  rw [dropZero, denote_substZero_eq]
  apply denote_congr_of_varCount
  intro v
  refine Fin.cases ?_ (fun _ _ => rfl) v
  intro hv
  exact (Nat.ne_of_gt hv h).elim

/-- The constant flag licenses copying an argument to this branch since the
branch's denotation after application is independent of that argument. -/
theorem isConst_discards {n : Nat} {t : LambdaKappa n} (h : isConst t = true)
    (env : Fin n → Behavior) (x y : Behavior) :
    Behavior.app (denote env t) x = Behavior.app (denote env t) y := by
  induction t with
  | bot => rw [denote_bot, bot_apply, bot_apply]
  | top => rw [denote_top, top_apply, top_apply]
  | var | lam | app => cases h
  | kon body => rw [denote_kon_apply, denote_kon_apply]
  | join a b iha ihb =>
    have hab := Bool.and_eq_true_iff.mp h
    rw [denote_join, sup_app, sup_app, iha hab.1, ihb hab.2]

/-- A flagged constant function may return a term distinct from itself. -/
theorem isConst_not_self_absorbing :
    ∃ t : LambdaKappa 0, isConst t = true ∧
      Behavior.app (denote Fin.elim0 t) ⊥ ≠ denote Fin.elim0 t := by
  refine ⟨.kon identity, rfl, ?_⟩
  rw [denote_kon_apply]
  intro h
  have hb := congrArg (fun f => Behavior.app f ⊥) h
  rw [denote_kon_apply, identity_apply] at hb
  have ht := congrArg (fun f => Behavior.app f (Top.top : Behavior)) hb
  apply Observation.Behavior.bot_ne_top
  simpa only [bot_apply, identity_apply] using ht

/-- A syntactically exposed non-bottom branch. A variable spine is witnessed
by assigning TOP to its head. A binder is witnessed by applying it to TOP
and continuing into the body. -/
inductive HeadWitness : {n : Nat} → LambdaKappa n → Prop where
  | top {n} : HeadWitness (.top : LambdaKappa n)
  | neutral {n} {t : LambdaKappa n} (h : isNeutral t = true) : HeadWitness t
  | lam {n} {body : LambdaKappa (n + 1)} : HeadWitness body → HeadWitness (.lam body)
  | kon {n} {body : LambdaKappa n} : HeadWitness body → HeadWitness (.kon body)
  | joinLeft {n} {a b : LambdaKappa n} : HeadWitness a → HeadWitness (.join a b)
  | joinRight {n} {a b : LambdaKappa n} : HeadWitness b → HeadWitness (.join a b)

private theorem denote_of_neutral {n : Nat} {t : LambdaKappa n} (h : isNeutral t = true) :
    denote (fun _ => Top.top) t = Top.top := by
  induction t with
  | var => rfl
  | app f a ih _ =>
    change Behavior.app (denote (fun _ => Top.top) f) (denote (fun _ => Top.top) a) = Top.top
    rw [ih h, top_apply]
  | top | bot | join | kon | lam => cases h

/-- A negative divergence certificate refutes an inequality to bottom that
is claimed to hold for every environment. -/
theorem HeadWitness.nonbottom {n : Nat} {t : LambdaKappa n} (h : HeadWitness t) :
    denote (fun _ => Top.top) t ≠ ⊥ := by
  induction h with
  | top => rw [denote_top]; exact Observation.Behavior.bot_ne_top.symm
  | neutral h => rw [denote_of_neutral h]; exact Observation.Behavior.bot_ne_top.symm
  | @lam n body _ ih =>
    intro hb
    have hh := denote_lam_apply (fun _ : Fin n => Top.top) body Top.top
    rw [hb, bot_apply] at hh
    have henv : Fin.cases (Top.top : Behavior) (fun _ : Fin n => Top.top) = fun _ => Top.top :=
      funext (fun i => Fin.cases rfl (fun _ => rfl) i)
    exact ih (henv ▸ hh.symm)
  | @kon n body _ ih =>
    intro hb
    have hh := denote_kon_apply (fun _ : Fin n => Top.top) body Top.top
    rw [hb, bot_apply] at hh
    exact ih hh.symm
  | joinLeft _ ih =>
    rw [denote_join]
    intro hb
    apply ih
    exact le_antisymm (hb ▸ le_sup_left) bot_le
  | joinRight _ ih =>
    rw [denote_join]
    intro hb
    apply ih
    exact le_antisymm (hb ▸ le_sup_right) bot_le

/-- Positive certificates for weak subsumption. Opening both sides models
comparison after applying them to a fresh variable. Application congruence
also covers comparison of the arguments of a common neutral head. -/
inductive WeakLE : {n : Nat} → LambdaKappa n → LambdaKappa n → Prop where
  | refl {n} (a : LambdaKappa n) : WeakLE a a
  | bot {n} (a : LambdaKappa n) : WeakLE .bot a
  | top {n} (a : LambdaKappa n) : WeakLE a .top
  | joinLeft {n} {a b c : LambdaKappa n} :
      WeakLE a c → WeakLE b c → WeakLE (.join a b) c
  | joinRightLeft {n} {a b c : LambdaKappa n} : WeakLE a b → WeakLE a (.join b c)
  | joinRightRight {n} {a b c : LambdaKappa n} : WeakLE a c → WeakLE a (.join b c)
  | app {n} {f g a b : LambdaKappa n} :
      WeakLE f g → WeakLE a b → WeakLE (.app f a) (.app g b)
  | lam {n} {a b : LambdaKappa (n + 1)} : WeakLE a b → WeakLE (.lam a) (.lam b)
  | kon {n} {a b : LambdaKappa n} : WeakLE a b → WeakLE (.kon a) (.kon b)
  | openBoth {n} {a b : LambdaKappa n} :
      WeakLE (.app (a.rename Fin.succ) (.var 0)) (.app (b.rename Fin.succ) (.var 0)) →
      WeakLE a b

theorem WeakLE.sound {n : Nat} {a b : LambdaKappa n} (h : WeakLE a b)
    (env : Fin n → Behavior) : denote env a ≤ denote env b := by
  induction h with
  | refl => exact le_rfl
  | bot => rw [denote_bot]; exact bot_le
  | top => rw [denote_top]; exact le_top
  | joinLeft _ _ iha ihb => rw [denote_join]; exact sup_le (iha env) (ihb env)
  | joinRightLeft _ ih => rw [denote_join]; exact (ih env).trans le_sup_left
  | joinRightRight _ ih => rw [denote_join]; exact (ih env).trans le_sup_right
  | app _ _ ihf iha => exact app_mono (ihf env) (iha env)
  | @lam _ a b _ ih =>
    apply Algebra.le_of_app_le
    intro x
    change Behavior.app (denote env (.lam a)) x ≤ Behavior.app (denote env (.lam b)) x
    rw [denote_lam_apply, denote_lam_apply]
    exact ih (Fin.cases x env)
  | @kon _ a b _ ih =>
    apply Algebra.le_of_app_le
    intro x
    change Behavior.app (denote env (.kon a)) x ≤ Behavior.app (denote env (.kon b)) x
    rw [denote_kon_apply, denote_kon_apply]
    exact ih env
  | @openBoth _ a b _ ih =>
    apply Algebra.le_of_app_le
    intro x
    have hx := ih (Fin.cases x env)
    change Behavior.app (denote (Fin.cases x env) (a.rename Fin.succ)) x ≤
      Behavior.app (denote (Fin.cases x env) (b.rename Fin.succ)) x at hx
    rw [denote_rename, denote_rename] at hx
    exact hx

/-- Local eager rules for a scoped copy policy. Beta through kappa and through
one side of an application expose smaller redex bodies without duplicating
the argument. Join distribution may discard the argument in flagged branches. -/
inductive EagerStep (canCopy : {n : Nat} → LambdaKappa n → Prop) :
    {n : Nat} → LambdaKappa n → LambdaKappa n → Prop where
  | konBot {n} : EagerStep canCopy (.kon .bot : LambdaKappa n) .bot
  | konTop {n} : EagerStep canCopy (.kon .top : LambdaKappa n) .top
  | konJoin {n} (a b : LambdaKappa n) :
      EagerStep canCopy (.kon (.join a b)) (.join (.kon a) (.kon b))
  | lamUnused {n} {body : LambdaKappa (n + 1)} (h : varCount 0 body = 0) :
      EagerStep canCopy (.lam body) (.kon (dropZero body))
  | lamJoin {n} (a b : LambdaKappa (n + 1)) :
      EagerStep canCopy (.lam (.join a b)) (.join (.lam a) (.lam b))
  | eta {n} {f : LambdaKappa (n + 1)} (h : varCount 0 f = 0) :
      EagerStep canCopy (.lam (.app f (.var 0))) (dropZero f)
  | appBot {n} (a : LambdaKappa n) : EagerStep canCopy (.app .bot a) .bot
  | appTop {n} (a : LambdaKappa n) : EagerStep canCopy (.app .top a) .top
  | appKon {n} (body a : LambdaKappa n) : EagerStep canCopy (.app (.kon body) a) body
  | beta {n} {body : LambdaKappa (n + 1)} {a : LambdaKappa n}
      (h : varCount 0 body ≤ 1 ∨ canCopy a) :
      EagerStep canCopy (.app (.lam body) a) (body.substZero a)
  | betaKon {n} (body : LambdaKappa (n + 1)) (a : LambdaKappa n) :
      EagerStep canCopy (.app (.lam (.kon body)) a) (.kon (.app (.lam body) a))
  | betaLeft {n} (f : LambdaKappa (n + 1)) {x : LambdaKappa (n + 1)} (a : LambdaKappa n)
      (h : varCount 0 x = 0) :
      EagerStep canCopy (.app (.lam (.app f x)) a) (.app (.app (.lam f) a) (dropZero x))
  | betaRight {n} {f : LambdaKappa (n + 1)} (x : LambdaKappa (n + 1)) (a : LambdaKappa n)
      (h : varCount 0 f = 0) :
      EagerStep canCopy (.app (.lam (.app f x)) a) (.app (dropZero f) (.app (.lam x) a))
  | appJoin {n} {f g a : LambdaKappa n} (h : canCopy a ∨ isConst f = true ∨ isConst g = true) :
      EagerStep canCopy (.app (.join f g) a) (.join (.app f a) (.app g a))
  | joinAssoc {n} (a b c : LambdaKappa n) :
      EagerStep canCopy (.join (.join a b) c) (.join a (.join b c))
  | joinComm {n} (a b : LambdaKappa n) : EagerStep canCopy (.join a b) (.join b a)
  | joinPrune {n} {a b : LambdaKappa n} (h : WeakLE a b) : EagerStep canCopy (.join a b) b

private theorem denote_app {n : Nat} (env : Fin n → Behavior) (f a : LambdaKappa n) :
    denote env (.app f a) = Behavior.app (denote env f) (denote env a) := rfl

/-- Every guarded root rule preserves contextual denotation for open terms. -/
theorem EagerStep.sound {canCopy : {n : Nat} → LambdaKappa n → Prop}
    {n : Nat} {a b : LambdaKappa n} (h : EagerStep canCopy a b) (env : Fin n → Behavior) :
    denote env a = denote env b := by
  cases h with
  | konBot =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_kon_apply, denote_bot, bot_apply]
  | konTop =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_kon_apply, denote_top, top_apply]
  | konJoin =>
    apply Observation.Behavior.ext
    intro x
    simp only [denote_kon_apply, denote_join, sup_app]
  | lamUnused h =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_lam_apply, denote_kon_apply, denote_dropZero env x h]
  | lamJoin =>
    apply Observation.Behavior.ext
    intro x
    simp only [denote_lam_apply, denote_join, sup_app]
  | eta h =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_lam_apply, denote_app, denote_dropZero env x h]
    rfl
  | appBot => rw [denote_app, denote_bot, bot_apply]
  | appTop => rw [denote_app, denote_top, top_apply]
  | appKon => exact denote_kon_apply ..
  | beta => exact denote_beta ..
  | betaKon =>
    apply Observation.Behavior.ext
    intro x
    rw [denote_app, denote_lam_apply, denote_kon_apply, denote_kon_apply, denote_app,
      denote_lam_apply]
  | betaLeft f a h =>
    simp only [denote_app, denote_lam_apply, denote_dropZero env (denote env a) h]
  | betaRight x a h =>
    simp only [denote_app, denote_lam_apply, denote_dropZero env (denote env a) h]
  | appJoin => rw [denote_app, denote_join, sup_app, denote_join, denote_app, denote_app]
  | joinAssoc => simp only [denote_join, sup_assoc]
  | joinComm => simp only [denote_join, sup_comm]
  | joinPrune h => rw [denote_join, sup_eq_right.mpr (h.sound env)]

end Hstar.LambdaKappa
