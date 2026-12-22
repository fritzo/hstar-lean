module

public import Hstar.LambdaKappa.EagerJoinBound
public import Hstar.LambdaKappa.FueledStep
import Hstar.LambdaKappa.EagerSize
import Hstar.LambdaKappa.EagerTermination
import Mathlib.Order.BoundedOrder.Lattice

/-!
# Constructor fact tables for eager lambda-kappa building and fueled stepping

Models the pre-loaded E-node caches (`app_cache_`, `kon`, `abs`, `join2_cache_`)
from `affine.facts` as a scoped `FactTable` consulted at suspended or normal
constructor calls during eager building.

Main results:
- Soundness (`EagerBuildWithFacts.sound`) and syntactic determinism
  (`EagerBuildWithFacts.deterministic`) for arbitrary sound fact tables.
- Closed fact tables (`ClosedFactTable.toFactTable`) are automatically
  rename-stable (`RenameStableFacts`) and commute with renaming/shifting
  (`EagerBuildWithFacts.rename`, `EagerBuildWithFacts.shift`).
- Open-fact counterexample (`open_fact_breaks_shift_commutation`): a sound open
  fact fires at index `0` and fails to fire after shifting to index `1`. Note
  that `EagerBuildWithFacts.sound` still holds for arbitrary sound open fact
  tables, so open shrinking facts remain denotationally sound when retained for
  table compression (only syntactic shift commutation requires closure).
- Termination counterexample (`sound_closed_fact_breaks_termination`): a sound
  closed expanding fact breaks `EagerBuildWithFacts` termination on a join-free
  closed input under `atomsOnly`.
- Sufficient conditions (`FactTable.JoinFreeShrinking` and
  `FactTable.SuspendedTargets`) preserve termination on join-free `atomsOnly`
  inputs (`eagerBuildWithFacts_atoms_joinFree`), preserve
  `ApplicationsSuspended atomsOnly`, and preserve positive fuel charging
  (`FueledStepWithFacts.cost_pos_of_checkpoints`,
  `FueledStepWithFacts.cost_pos_after_build_atoms`).
-/

@[expose] public section

namespace Hstar.LambdaKappa

open Observation (Behavior)

/-! ## Fact tables and fact-aware eager construction -/

/-- Constructor-keyed fact table consulted at suspended or normal constructor
calls. -/
structure FactTable where
  app : {n : Nat} → LambdaKappa n → LambdaKappa n → Option (LambdaKappa n)
  kon : {n : Nat} → LambdaKappa n → Option (LambdaKappa n)
  lam : {n : Nat} → LambdaKappa (n + 1) → Option (LambdaKappa n)
  join : {n : Nat} → LambdaKappa n → LambdaKappa n → Option (LambdaKappa n)

/-- The empty fact table, matching eager building without pre-loaded facts. -/
def FactTable.empty : FactTable where
  app _ _ := none
  kon _ := none
  lam _ := none
  join _ _ := none

/-- Every entry in a fact table preserves contextual denotation for all
environments. -/
structure FactTable.Sound (facts : FactTable) : Prop where
  app : ∀ {n} {f a r : LambdaKappa n}, facts.app f a = some r →
    ∀ env : Fin n → Behavior, denote env (.app f a) = denote env r
  kon : ∀ {n} {b r : LambdaKappa n}, facts.kon b = some r →
    ∀ env : Fin n → Behavior, denote env (.kon b) = denote env r
  lam : ∀ {n} {b : LambdaKappa (n + 1)} {r : LambdaKappa n}, facts.lam b = some r →
    ∀ env : Fin n → Behavior, denote env (.lam b) = denote env r
  join : ∀ {n} {l r out : LambdaKappa n}, facts.join l r = some out →
    ∀ env : Fin n → Behavior, denote env (.join l r) = denote env out

theorem FactTable.empty_sound : FactTable.empty.Sound where
  app h := by cases h
  kon h := by cases h
  lam h := by cases h
  join h := by cases h

/-- Fast join rules with a fallback lookup in `facts.join` on non-extremal
inputs. -/
def joinConstantsWithFacts (facts : FactTable) {n : Nat} :
    LambdaKappa n → LambdaKappa n → LambdaKappa n
  | .bot, b => b
  | a, .bot => a
  | .top, _ | _, .top => .top
  | a, b => (facts.join a b).getD (.join a b)

theorem joinConstantsWithFacts_empty {n : Nat} (a b : LambdaKappa n) :
    joinConstantsWithFacts .empty a b = joinConstants a b := by
  cases a <;> cases b <;> rfl

theorem denote_joinConstantsWithFacts {facts : FactTable} (hfacts : facts.Sound)
    {n : Nat} (env : Fin n → Behavior) (a b : LambdaKappa n) :
    denote env (joinConstantsWithFacts facts a b) = denote env (.join a b) := by
  have hbot : denote env .bot = ⊥ := Observation.Behavior.denote_bottom
  have htop : denote env .top = Top.top := Observation.Behavior.denote_top
  have hnorm : ∀ (x y : LambdaKappa n),
      denote env ((facts.join x y).getD (.join x y)) = denote env (.join x y) := by
    intro x y
    cases hj : facts.join x y with
    | none => rfl
    | some out => exact (hfacts.join hj env).symm
  cases a <;> cases b <;>
    first
    | exact hnorm _ _
    | simp only [joinConstantsWithFacts, denote_join, hbot, htop, sup_bot_eq, bot_sup_eq,
        sup_top_eq, top_sup_eq]

/-- Constant binder constructor consulting `facts.kon` on non-extremal,
non-join bodies. -/
def eagerKonWithFacts (facts : FactTable) {n : Nat} : LambdaKappa n → LambdaKappa n
  | .bot => .bot
  | .top => .top
  | .join a b => joinConstantsWithFacts facts (eagerKonWithFacts facts a) (eagerKonWithFacts facts b)
  | b => (facts.kon b).getD (.kon b)

theorem eagerKonWithFacts_empty {n : Nat} (b : LambdaKappa n) :
    eagerKonWithFacts .empty b = eagerKon b := by
  induction b with
  | var | bot | top | app | lam | kon => rfl
  | join a b iha ihb =>
    simp only [eagerKonWithFacts, eagerKon, iha, ihb, joinConstantsWithFacts_empty]

theorem denote_eagerKonWithFacts {facts : FactTable} (hfacts : facts.Sound)
    {n : Nat} (env : Fin n → Behavior) (body : LambdaKappa n) :
    denote env (eagerKonWithFacts facts body) = denote env (.kon body) := by
  induction body with
  | bot => exact ((EagerStep.konBot (canCopy := fun _ => False)).sound env).symm
  | top => exact ((EagerStep.konTop (canCopy := fun _ => False)).sound env).symm
  | var | app | lam | kon =>
    dsimp only [eagerKonWithFacts]
    cases hk : facts.kon _ with
    | none => rfl
    | some r => exact (hfacts.kon hk env).symm
  | join a b iha ihb =>
    rw [eagerKonWithFacts, denote_joinConstantsWithFacts hfacts, denote_join, iha env, ihb env,
      ← denote_join]
    exact ((EagerStep.konJoin (canCopy := fun _ => False) a b).sound env).symm

/-- Lambda constructor consulting `facts.lam` when no unused-variable, join, or
eta simplification applies. -/
def eagerLamWithFacts (facts : FactTable) {n : Nat} (body : LambdaKappa (n + 1)) : LambdaKappa n :=
  if varCount 0 body = 0 then eagerKonWithFacts facts (dropZero body)
  else
    match body with
    | .join a b =>
      joinConstantsWithFacts facts (eagerLamWithFacts facts a) (eagerLamWithFacts facts b)
    | .app f (.var v) =>
      if v = 0 ∧ varCount 0 f = 0 then dropZero f else (facts.lam body).getD (.lam body)
    | _ => (facts.lam body).getD (.lam body)

theorem eagerLamWithFacts_empty {n : Nat} (body : LambdaKappa (n + 1)) :
    eagerLamWithFacts .empty body = eagerLam body := by
  rw [eagerLamWithFacts.eq_def, eagerLam.eq_def]
  split
  · exact eagerKonWithFacts_empty _
  · cases body with
    | join a b =>
      simp only [joinConstantsWithFacts_empty, eagerLamWithFacts_empty a, eagerLamWithFacts_empty b]
    | app f a =>
      cases a with
      | var v =>
        dsimp only
        split <;> rfl
      | bot | top | app | join | kon | lam => rfl
    | var | bot | top | kon | lam => rfl

theorem denote_eagerLamWithFacts {facts : FactTable} (hfacts : facts.Sound)
    {n : Nat} (env : Fin n → Behavior) (body : LambdaKappa (n + 1)) :
    denote env (eagerLamWithFacts facts body) = denote env (.lam body) := by
  have hnorm : ∀ (b : LambdaKappa (n + 1)),
      denote env ((facts.lam b).getD (.lam b)) = denote env (.lam b) := by
    intro b
    cases hl : facts.lam b with
    | none => rfl
    | some r => exact (hfacts.lam hl env).symm
  by_cases hu : varCount 0 body = 0
  · rw [eagerLamWithFacts.eq_def, ite_eq_left hu, denote_eagerKonWithFacts hfacts]
    exact ((EagerStep.lamUnused (canCopy := fun _ => False) hu).sound env).symm
  · cases body with
    | join a b =>
      rw [eagerLamWithFacts.eq_def, ite_eq_right hu, denote_joinConstantsWithFacts hfacts,
        denote_join, denote_eagerLamWithFacts hfacts env a, denote_eagerLamWithFacts hfacts env b,
        ← denote_join]
      exact ((EagerStep.lamJoin (canCopy := fun _ => False) a b).sound env).symm
    | app f a =>
      cases a with
      | var v =>
        rw [eagerLamWithFacts.eq_def, ite_eq_right hu]
        change denote env (if v = 0 ∧ varCount 0 f = 0 then dropZero f else
          (facts.lam (.app f (.var v))).getD (.lam (.app f (.var v)))) = _
        by_cases h : v = 0 ∧ varCount 0 f = 0
        · rw [ite_eq_left h]
          obtain ⟨rfl, hf⟩ := h
          exact ((EagerStep.eta (canCopy := fun _ => False) hf).sound env).symm
        · rw [ite_eq_right h]
          exact hnorm _
      | bot | top | app | join | kon | lam =>
        rw [eagerLamWithFacts.eq_def, ite_eq_right hu]
        exact hnorm _
    | var | bot | top | kon | lam =>
      rw [eagerLamWithFacts.eq_def, ite_eq_right hu]
      exact hnorm _

/-- Bottom-up eager construction with a constructor fact table. Suspended
applications (`eagerAppRoot copy g b = none`) consult `facts.app` before
retaining `.app g b`, and binder/join constructors consult `facts.kon`,
`facts.lam`, and `facts.join`. -/
inductive EagerBuildWithFacts (copy : {n : Nat} → LambdaKappa n → Bool) (facts : FactTable) :
    {n : Nat} → LambdaKappa n → LambdaKappa n → Prop where
  | var {n} (v : Fin n) : EagerBuildWithFacts copy facts (.var v) (.var v)
  | bot {n} : EagerBuildWithFacts copy facts (.bot : LambdaKappa n) .bot
  | top {n} : EagerBuildWithFacts copy facts (.top : LambdaKappa n) .top
  | kon {n} {a b : LambdaKappa n} :
      EagerBuildWithFacts copy facts a b →
      EagerBuildWithFacts copy facts (.kon a) (eagerKonWithFacts facts b)
  | lam {n} {a b : LambdaKappa (n + 1)} :
      EagerBuildWithFacts copy facts a b →
      EagerBuildWithFacts copy facts (.lam a) (eagerLamWithFacts facts b)
  | join {n} {a b x y : LambdaKappa n} :
      EagerBuildWithFacts copy facts a x → EagerBuildWithFacts copy facts b y →
      EagerBuildWithFacts copy facts (.join a b) (joinConstantsWithFacts facts x y)
  | appKeep {n} {f a g b : LambdaKappa n} :
      EagerBuildWithFacts copy facts f g → EagerBuildWithFacts copy facts a b →
      eagerAppRoot copy g b = none → facts.app g b = none →
      EagerBuildWithFacts copy facts (.app f a) (.app g b)
  | appFact {n} {f a g b r : LambdaKappa n} :
      EagerBuildWithFacts copy facts f g → EagerBuildWithFacts copy facts a b →
      eagerAppRoot copy g b = none → facts.app g b = some r →
      EagerBuildWithFacts copy facts (.app f a) r
  | appStep {n} {f a g b out : LambdaKappa n}
      {r : {t // EagerStep (fun u => copy u = true) (.app g b) t}} :
      EagerBuildWithFacts copy facts f g → EagerBuildWithFacts copy facts a b →
      eagerAppRoot copy g b = some r → EagerBuildWithFacts copy facts r.val out →
      EagerBuildWithFacts copy facts (.app f a) out

/-- With the empty fact table, `EagerBuildWithFacts` agrees with `EagerBuild`. -/
theorem eagerBuildWithFacts_empty_iff {copy : {n : Nat} → LambdaKappa n → Bool}
    {n : Nat} {t u : LambdaKappa n} :
    EagerBuildWithFacts copy .empty t u ↔ EagerBuild copy t u := by
  constructor
  · intro h
    induction h with
    | var v => exact .var v
    | bot => exact .bot
    | top => exact .top
    | kon _ ih => rw [eagerKonWithFacts_empty]; exact .kon ih
    | lam _ ih => rw [eagerLamWithFacts_empty]; exact .lam ih
    | join _ _ ih₁ ih₂ => rw [joinConstantsWithFacts_empty]; exact .join ih₁ ih₂
    | appKeep _ _ he _ ihf iha => exact .appKeep ihf iha he
    | appFact _ _ _ hf => cases hf
    | appStep _ _ he _ ihf iha ihr => exact .appStep ihf iha he ihr
  · intro h
    induction h with
    | var v => exact .var v
    | bot => exact .bot
    | top => exact .top
    | kon _ ih => rw [← eagerKonWithFacts_empty]; exact .kon ih
    | lam _ ih => rw [← eagerLamWithFacts_empty]; exact .lam ih
    | join _ _ ih₁ ih₂ => rw [← joinConstantsWithFacts_empty]; exact .join ih₁ ih₂
    | appKeep _ _ he ihf iha => exact .appKeep ihf iha he rfl
    | appStep _ _ he _ ihf iha ihr => exact .appStep ihf iha he ihr

/-! ## Soundness and determinism -/

/-- A semantically sound fact table preserves contextual denotation across
`EagerBuildWithFacts`. -/
theorem EagerBuildWithFacts.sound {copy : {n : Nat} → LambdaKappa n → Bool} {facts : FactTable}
    (hfacts : facts.Sound) {n : Nat} {a b : LambdaKappa n}
    (h : EagerBuildWithFacts copy facts a b) (env : Fin n → Behavior) :
    denote env a = denote env b := by
  induction h with
  | var | bot | top => rfl
  | kon _ ih =>
    rw [denote_eagerKonWithFacts hfacts]
    apply Observation.Behavior.ext
    intro x
    rw [denote_kon_apply, denote_kon_apply, ih]
  | lam _ ih =>
    rw [denote_eagerLamWithFacts hfacts]
    apply Observation.Behavior.ext
    intro x
    rw [denote_lam_apply, denote_lam_apply, ih]
  | join _ _ iha ihb =>
    rw [denote_joinConstantsWithFacts hfacts, denote_join, denote_join, iha, ihb]
  | appKeep _ _ _ _ ihf iha =>
    exact congrArg₂ Observation.Behavior.app (ihf env) (iha env)
  | appFact _ _ _ hfact ihf iha =>
    exact (congrArg₂ Observation.Behavior.app (ihf env) (iha env)).trans (hfacts.app hfact env)
  | appStep _ _ hr _ ihf iha ihr =>
    exact (congrArg₂ Observation.Behavior.app (ihf env) (iha env)).trans
      ((eagerAppRoot_sound _ _ _ env hr).trans (ihr env))

/-- For a fixed copy policy and fact table, `EagerBuildWithFacts` is
syntactically deterministic. -/
theorem EagerBuildWithFacts.deterministic {copy : {n : Nat} → LambdaKappa n → Bool}
    {facts : FactTable} {n : Nat} {t u v : LambdaKappa n}
    (hu : EagerBuildWithFacts copy facts t u) (hv : EagerBuildWithFacts copy facts t v) :
    u = v := by
  induction hu with
  | var | bot | top => cases hv; rfl
  | kon _ ih => cases hv with | kon h => rw [ih h]
  | lam _ ih => cases hv with | lam h => rw [ih h]
  | join _ _ ih₁ ih₂ => cases hv with | join h₁ h₂ => rw [ih₁ h₁, ih₂ h₂]
  | appKeep _ _ he hf ihf iha =>
    cases hv with
    | appKeep hg hb _ _ => rw [ihf hg, iha hb]
    | appFact hg hb _ hf' =>
      obtain rfl := ihf hg
      obtain rfl := iha hb
      rw [hf] at hf'
      cases hf'
    | appStep hg hb he' _ =>
      obtain rfl := ihf hg
      obtain rfl := iha hb
      rw [he] at he'
      cases he'
  | appFact _ _ he hf ihf iha =>
    cases hv with
    | appKeep hg hb _ hf' =>
      obtain rfl := ihf hg
      obtain rfl := iha hb
      rw [hf] at hf'
      cases hf'
    | appFact hg hb _ hf' =>
      obtain rfl := ihf hg
      obtain rfl := iha hb
      rw [hf] at hf'
      cases hf'
      rfl
    | appStep hg hb he' _ =>
      obtain rfl := ihf hg
      obtain rfl := iha hb
      rw [he] at he'
      cases he'
  | appStep _ _ he _ ihf iha ihr =>
    cases hv with
    | appKeep hg hb he' _ =>
      rw [← ihf hg, ← iha hb, he] at he'
      cases he'
    | appFact hg hb he' _ =>
      rw [← ihf hg, ← iha hb, he] at he'
      cases he'
    | appStep hg hb he' hr =>
      obtain rfl := ihf hg
      obtain rfl := iha hb
      rw [he] at he'
      cases he'
      exact ihr hr

/-! ## Closed facts, rename stability, and open-fact counterexample -/

private theorem rename_comp {n m k : Nat} (ρ₁ : Fin n → Fin m) (ρ₂ : Fin m → Fin k)
    (t : LambdaKappa n) :
    (t.rename ρ₁).rename ρ₂ = t.rename (fun v => ρ₂ (ρ₁ v)) := by
  induction t generalizing m k with
  | var | bot | top => rfl
  | app f a ihf iha | join f a ihf iha =>
    simp only [rename, ihf, iha]
  | kon b ih => simp only [rename, ih]
  | lam b ih =>
    simp only [rename]
    congr 1
    rw [ih]
    congr 1
    funext v
    refine Fin.cases rfl (fun _ => rfl) v

private theorem rename_subst {n m k : Nat} (t : LambdaKappa n) (σ : Fin n → LambdaKappa m)
    (ρ : Fin m → Fin k) :
    (t.subst σ).rename ρ = t.subst (fun v => (σ v).rename ρ) := by
  induction t generalizing m k with
  | var | bot | top => rfl
  | app f a ihf iha | join f a ihf iha =>
    simp only [subst, rename, ihf, iha]
  | kon b ih => simp only [subst, rename, ih]
  | lam b ih =>
    simp only [subst, rename]
    congr 1
    rw [ih]
    congr 1
    funext v
    refine Fin.cases rfl (fun i => ?_) v
    change ((σ i).rename Fin.succ).rename (liftRen ρ) = ((σ i).rename ρ).rename Fin.succ
    rw [rename_comp, rename_comp]
    rfl

private theorem subst_rename {n m k : Nat} (t : LambdaKappa n) (ρ : Fin n → Fin m)
    (σ : Fin m → LambdaKappa k) :
    (t.rename ρ).subst σ = t.subst (fun v => σ (ρ v)) := by
  induction t generalizing m k with
  | var | bot | top => rfl
  | app f a ihf iha | join f a ihf iha =>
    simp only [rename, subst, ihf, iha]
  | kon b ih => simp only [rename, subst, ih]
  | lam b ih =>
    simp only [rename, subst]
    congr 1
    rw [ih]
    congr 1
    funext v
    refine Fin.cases rfl (fun _ => rfl) v

private theorem substZero_rename {n m : Nat} (body : LambdaKappa (n + 1)) (a : LambdaKappa n)
    (ρ : Fin n → Fin m) :
    (body.substZero a).rename ρ = (body.rename (liftRen ρ)).substZero (a.rename ρ) := by
  rw [substZero, substZero, rename_subst, subst_rename]
  congr 1
  funext v
  refine Fin.cases rfl (fun _ => rfl) v

private theorem dropZero_rename {n m : Nat} (body : LambdaKappa (n + 1)) (ρ : Fin n → Fin m) :
    (dropZero body).rename ρ = dropZero (body.rename (liftRen ρ)) :=
  substZero_rename body .bot ρ

private theorem fin_succ_injective {n : Nat} :
    Function.Injective (Fin.succ : Fin n → Fin (n + 1)) :=
  fun _ _ h => Fin.succ_inj.mp h

private theorem liftRen_injective {n m : Nat} {ρ : Fin n → Fin m} (hρ : Function.Injective ρ) :
    Function.Injective (liftRen ρ) := by
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases (fun _ => rfl) (fun j hab => ?_) b
    exact (Fin.succ_ne_zero (ρ j) hab.symm).elim
  · refine Fin.cases (fun hab => ?_) (fun j hab => ?_) b
    · exact (Fin.succ_ne_zero (ρ i) hab).elim
    · exact congrArg Fin.succ (hρ (fin_succ_injective hab))

private theorem varCount_rename_of_injective {n m : Nat} {ρ : Fin n → Fin m}
    (hρ : Function.Injective ρ) (v : Fin n) (t : LambdaKappa n) :
    varCount (ρ v) (t.rename ρ) = varCount v t := by
  induction t generalizing m with
  | var w =>
    simp only [rename, varCount]
    by_cases h : v = w
    · subst h; simp
    · have hne : ρ v ≠ ρ w := fun he => h (hρ he)
      simp [h, hne]
  | bot | top => rfl
  | app f a ihf iha | join f a ihf iha =>
    simp only [rename, varCount, ihf hρ, iha hρ]
  | kon b ih => exact ih hρ v
  | lam b ih =>
    change varCount (liftRen ρ v.succ) (b.rename (liftRen ρ)) = varCount v.succ b
    exact ih (liftRen_injective hρ) v.succ

private theorem varCount_zero_rename_liftRen {n m : Nat} {ρ : Fin n → Fin m}
    (hρ : Function.Injective ρ) (t : LambdaKappa (n + 1)) :
    varCount 0 (t.rename (liftRen ρ)) = varCount 0 t :=
  varCount_rename_of_injective (liftRen_injective hρ) 0 t

private theorem isConst_rename {n m : Nat} (ρ : Fin n → Fin m) (t : LambdaKappa n) :
    isConst (t.rename ρ) = isConst t := by
  induction t generalizing m with
  | var | bot | top | lam | kon | app => rfl
  | join a b iha ihb => simp only [rename, isConst, iha, ihb]

/-- Restrict a term along a partial variable map, failing if any free variable
maps to `none`. -/
def tryRestrict {n m : Nat} (p : Fin n → Option (Fin m)) : LambdaKappa n → Option (LambdaKappa m)
  | .var v => (p v).map .var
  | .bot => some .bot
  | .top => some .top
  | .app f a =>
    match tryRestrict p f, tryRestrict p a with
    | some f', some a' => some (.app f' a')
    | _, _ => none
  | .join l r =>
    match tryRestrict p l, tryRestrict p r with
    | some l', some r' => some (.join l' r')
    | _, _ => none
  | .kon b => (tryRestrict p b).map .kon
  | .lam b => (tryRestrict (Fin.cases (some 0) (fun v => (p v).map Fin.succ)) b).map .lam

private theorem tryRestrict_rename {n m k : Nat} (p : Fin m → Option (Fin k))
    (ρ : Fin n → Fin m) (t : LambdaKappa n) :
    tryRestrict p (t.rename ρ) = tryRestrict (fun v => p (ρ v)) t := by
  induction t generalizing m k with
  | var | bot | top => rfl
  | app f a ihf iha => simp only [rename, tryRestrict, ihf, iha]
  | join l r ihl ihr => simp only [rename, tryRestrict, ihl, ihr]
  | kon b ih => simp only [rename, tryRestrict, ih]
  | lam b ih =>
    simp only [rename, tryRestrict]
    congr 1
    rw [ih]
    congr 1
    funext v
    refine Fin.cases rfl (fun _ => rfl) v

private theorem tryRestrict_some_rename {n m : Nat} {p : Fin n → Option (Fin m)}
    {ρ : Fin m → Fin n} (h : ∀ v w, p v = some w → ρ w = v)
    {t : LambdaKappa n} {u : LambdaKappa m} (ht : tryRestrict p t = some u) :
    u.rename ρ = t := by
  induction t generalizing m with
  | var v =>
    simp only [tryRestrict] at ht
    cases hp : p v with
    | none => simp [hp] at ht
    | some w =>
      simp only [hp, Option.map_some, Option.some.injEq] at ht
      subst ht
      exact congrArg LambdaKappa.var (h v w hp)
  | bot => cases ht; rfl
  | top => cases ht; rfl
  | app f a ihf iha =>
    simp only [tryRestrict] at ht
    cases hf : tryRestrict p f with
    | none => simp [hf] at ht
    | some f' =>
      cases ha : tryRestrict p a with
      | none => simp [hf, ha] at ht
      | some a' =>
        simp only [hf, ha, Option.some.injEq] at ht
        subst ht
        exact congrArg₂ LambdaKappa.app (ihf h hf) (iha h ha)
  | join l r ihl ihr =>
    simp only [tryRestrict] at ht
    cases hl : tryRestrict p l with
    | none => simp [hl] at ht
    | some l' =>
      cases hr : tryRestrict p r with
      | none => simp [hl, hr] at ht
      | some r' =>
        simp only [hl, hr, Option.some.injEq] at ht
        subst ht
        exact congrArg₂ LambdaKappa.join (ihl h hl) (ihr h hr)
  | kon b ih =>
    simp only [tryRestrict] at ht
    cases hb : tryRestrict p b with
    | none => simp [hb] at ht
    | some b' =>
      simp only [hb, Option.map_some, Option.some.injEq] at ht
      subst ht
      exact congrArg LambdaKappa.kon (ih h hb)
  | lam b ih =>
    simp only [tryRestrict] at ht
    cases hb : tryRestrict (Fin.cases (some 0) (fun v => (p v).map Fin.succ)) b with
    | none => simp [hb] at ht
    | some b' =>
      simp only [hb, Option.map_some, Option.some.injEq] at ht
      subst ht
      apply congrArg LambdaKappa.lam
      apply ih _ hb
      intro v w
      refine Fin.cases (fun hw => ?_) (fun i hw => ?_) v
      · cases hw
        rfl
      · change (p i).map Fin.succ = some w at hw
        cases hp : p i with
        | none => rw [hp] at hw; cases hw
        | some w' =>
          rw [hp] at hw
          cases hw
          exact congrArg Fin.succ (h i w' hp)

/-- Check whether a term has no free variables, returning its closed scope-0
representation. -/
def tryClose {n : Nat} (t : LambdaKappa n) : Option (LambdaKappa 0) :=
  tryRestrict (fun _ => none) t

/-- Check whether a lambda body uses no free variables outside index `0`,
returning its scope-1 representation. -/
def tryCloseOne {n : Nat} (t : LambdaKappa (n + 1)) : Option (LambdaKappa 1) :=
  tryRestrict (Fin.cases (some 0) (fun _ => none)) t

theorem tryClose_rename {n m : Nat} (ρ : Fin n → Fin m) (t : LambdaKappa n) :
    tryClose (t.rename ρ) = tryClose t :=
  tryRestrict_rename (fun _ => none) ρ t

theorem tryCloseOne_rename_liftRen {n m : Nat} (ρ : Fin n → Fin m) (t : LambdaKappa (n + 1)) :
    tryCloseOne (t.rename (liftRen ρ)) = tryCloseOne t := by
  unfold tryCloseOne
  rw [tryRestrict_rename]
  congr 1
  funext v
  refine Fin.cases rfl (fun _ => rfl) v

private theorem tryClose_eq_some_rename {n : Nat} {t : LambdaKappa n} {t₀ : LambdaKappa 0}
    (h : tryClose t = some t₀) : t₀.rename Fin.elim0 = t :=
  tryRestrict_some_rename (fun _ _ hp => by cases hp) h

private theorem tryCloseOne_eq_some_rename {n : Nat} {t : LambdaKappa (n + 1)}
    {t₁ : LambdaKappa 1} (h : tryCloseOne t = some t₁) :
    t₁.rename (liftRen Fin.elim0) = t := by
  apply tryRestrict_some_rename _ h
  intro v w
  refine Fin.cases (fun hw => ?_) (fun _ hw => ?_) v
  · cases hw
    rfl
  · cases hw

private theorem rename_elim0_rename {n m : Nat} (ρ : Fin n → Fin m) (t : LambdaKappa 0) :
    (t.rename Fin.elim0).rename ρ = t.rename Fin.elim0 := by
  rw [rename_comp]
  congr 1
  funext v
  exact Fin.elim0 v

/-- A closed fact table stores constructor rewrites over closed terms (scope `0`,
or scope `1` for lambda bodies). -/
structure ClosedFactTable where
  app : LambdaKappa 0 → LambdaKappa 0 → Option (LambdaKappa 0)
  kon : LambdaKappa 0 → Option (LambdaKappa 0)
  lam : LambdaKappa 1 → Option (LambdaKappa 0)
  join : LambdaKappa 0 → LambdaKappa 0 → Option (LambdaKappa 0)

/-- Soundness of a closed fact table at the empty environment. -/
structure ClosedFactTable.Sound (cf : ClosedFactTable) : Prop where
  app : ∀ {f a r : LambdaKappa 0}, cf.app f a = some r →
    denote Fin.elim0 (.app f a) = denote Fin.elim0 r
  kon : ∀ {b r : LambdaKappa 0}, cf.kon b = some r →
    denote Fin.elim0 (.kon b) = denote Fin.elim0 r
  lam : ∀ {b : LambdaKappa 1} {r : LambdaKappa 0}, cf.lam b = some r →
    denote Fin.elim0 (.lam b) = denote Fin.elim0 r
  join : ∀ {l r out : LambdaKappa 0}, cf.join l r = some out →
    denote Fin.elim0 (.join l r) = denote Fin.elim0 out

/-- Lift a closed fact table to every scope by matching closed subterms and
weakening the closed result into the ambient scope. -/
def ClosedFactTable.toFactTable (cf : ClosedFactTable) : FactTable where
  app f a :=
    match tryClose f, tryClose a with
    | some f₀, some a₀ => (cf.app f₀ a₀).map (rename Fin.elim0)
    | _, _ => none
  kon b :=
    match tryClose b with
    | some b₀ => (cf.kon b₀).map (rename Fin.elim0)
    | none => none
  lam b :=
    match tryCloseOne b with
    | some b₁ => (cf.lam b₁).map (rename Fin.elim0)
    | none => none
  join l r :=
    match tryClose l, tryClose r with
    | some l₀, some r₀ => (cf.join l₀ r₀).map (rename Fin.elim0)
    | _, _ => none

private theorem denote_rename_elim0 {n : Nat} (env : Fin n → Behavior) (t : LambdaKappa 0) :
    denote env (t.rename Fin.elim0) = denote Fin.elim0 t := by
  rw [denote_rename]
  congr 1
  funext v
  exact Fin.elim0 v

theorem ClosedFactTable.toFactTable_sound {cf : ClosedFactTable} (h : cf.Sound) :
    cf.toFactTable.Sound where
  app {n f a r} hf env := by
    dsimp only [ClosedFactTable.toFactTable] at hf
    cases hf₀ : tryClose f with
    | none => simp [hf₀] at hf
    | some f₀ =>
      cases ha₀ : tryClose a with
      | none => simp [hf₀, ha₀] at hf
      | some a₀ =>
        simp only [hf₀, ha₀] at hf
        cases hcf : cf.app f₀ a₀ with
        | none => simp [hcf] at hf
        | some r₀ =>
          simp only [hcf, Option.map_some, Option.some.injEq] at hf
          subst hf
          rw [← tryClose_eq_some_rename hf₀, ← tryClose_eq_some_rename ha₀]
          change denote env ((LambdaKappa.app f₀ a₀).rename Fin.elim0) = _
          rw [denote_rename_elim0, denote_rename_elim0]
          exact h.app hcf
  kon {n b r} hk env := by
    dsimp only [ClosedFactTable.toFactTable] at hk
    cases hb₀ : tryClose b with
    | none => simp [hb₀] at hk
    | some b₀ =>
      simp only [hb₀] at hk
      cases hcf : cf.kon b₀ with
      | none => simp [hcf] at hk
      | some r₀ =>
        simp only [hcf, Option.map_some, Option.some.injEq] at hk
        subst hk
        rw [← tryClose_eq_some_rename hb₀]
        change denote env ((LambdaKappa.kon b₀).rename Fin.elim0) = _
        rw [denote_rename_elim0, denote_rename_elim0]
        exact h.kon hcf
  lam {n b r} hl env := by
    dsimp only [ClosedFactTable.toFactTable] at hl
    cases hb₁ : tryCloseOne b with
    | none => simp [hb₁] at hl
    | some b₁ =>
      simp only [hb₁] at hl
      cases hcf : cf.lam b₁ with
      | none => simp [hcf] at hl
      | some r₀ =>
        simp only [hcf, Option.map_some, Option.some.injEq] at hl
        subst hl
        rw [← tryCloseOne_eq_some_rename hb₁]
        change denote env ((LambdaKappa.lam b₁).rename Fin.elim0) = _
        rw [denote_rename_elim0, denote_rename_elim0]
        exact h.lam hcf
  join {n l r out} hj env := by
    dsimp only [ClosedFactTable.toFactTable] at hj
    cases hl₀ : tryClose l with
    | none => simp [hl₀] at hj
    | some l₀ =>
      cases hr₀ : tryClose r with
      | none => simp [hl₀, hr₀] at hj
      | some r₀ =>
        simp only [hl₀, hr₀] at hj
        cases hcf : cf.join l₀ r₀ with
        | none => simp [hcf] at hj
        | some out₀ =>
          simp only [hcf, Option.map_some, Option.some.injEq] at hj
          subst hj
          rw [← tryClose_eq_some_rename hl₀, ← tryClose_eq_some_rename hr₀]
          change denote env ((LambdaKappa.join l₀ r₀).rename Fin.elim0) = _
          rw [denote_rename_elim0, denote_rename_elim0]
          exact h.join hcf

/-- A fact table is rename-stable if every lookup commutes with injective
renamings (in particular, with `Fin.succ` shifting). -/
structure RenameStableFacts (facts : FactTable) : Prop where
  app : ∀ {n m} (ρ : Fin n → Fin m), Function.Injective ρ →
    ∀ (f a : LambdaKappa n),
      facts.app (f.rename ρ) (a.rename ρ) = (facts.app f a).map (rename ρ)
  kon : ∀ {n m} (ρ : Fin n → Fin m), Function.Injective ρ →
    ∀ (b : LambdaKappa n),
      facts.kon (b.rename ρ) = (facts.kon b).map (rename ρ)
  lam : ∀ {n m} (ρ : Fin n → Fin m), Function.Injective ρ →
    ∀ (b : LambdaKappa (n + 1)),
      facts.lam (b.rename (liftRen ρ)) = (facts.lam b).map (rename ρ)
  join : ∀ {n m} (ρ : Fin n → Fin m), Function.Injective ρ →
    ∀ (l r : LambdaKappa n),
      facts.join (l.rename ρ) (r.rename ρ) = (facts.join l r).map (rename ρ)

/-- Every closed fact table lifts to a rename-stable fact table. -/
theorem ClosedFactTable.toFactTable_renameStable (cf : ClosedFactTable) :
    RenameStableFacts cf.toFactTable where
  app ρ _ f a := by
    dsimp only [ClosedFactTable.toFactTable]
    rw [tryClose_rename, tryClose_rename]
    cases tryClose f <;> cases tryClose a <;> try rfl
    simp only [Option.map_map]
    congr 1
    funext t
    exact (rename_elim0_rename ρ t).symm
  kon ρ _ b := by
    dsimp only [ClosedFactTable.toFactTable]
    rw [tryClose_rename]
    cases tryClose b <;> try rfl
    simp only [Option.map_map]
    congr 1
    funext t
    exact (rename_elim0_rename ρ t).symm
  lam ρ _ b := by
    dsimp only [ClosedFactTable.toFactTable]
    rw [tryCloseOne_rename_liftRen]
    cases tryCloseOne b <;> try rfl
    simp only [Option.map_map]
    congr 1
    funext t
    exact (rename_elim0_rename ρ t).symm
  join ρ _ l r := by
    dsimp only [ClosedFactTable.toFactTable]
    rw [tryClose_rename, tryClose_rename]
    cases tryClose l <;> cases tryClose r <;> try rfl
    simp only [Option.map_map]
    congr 1
    funext t
    exact (rename_elim0_rename ρ t).symm

private theorem joinConstantsWithFacts_rename {facts : FactTable}
    (hfacts : RenameStableFacts facts) {n m : Nat} {ρ : Fin n → Fin m}
    (hρ : Function.Injective ρ) (a b : LambdaKappa n) :
    joinConstantsWithFacts facts (a.rename ρ) (b.rename ρ) =
      (joinConstantsWithFacts facts a b).rename ρ := by
  have hnorm : ∀ (x y : LambdaKappa n),
      (facts.join (x.rename ρ) (y.rename ρ)).getD (.join (x.rename ρ) (y.rename ρ)) =
        ((facts.join x y).getD (.join x y)).rename ρ := by
    intro x y
    rw [hfacts.join ρ hρ x y]
    cases facts.join x y <;> rfl
  cases a <;> cases b <;> first | rfl | exact hnorm _ _

private theorem eagerKonWithFacts_rename {facts : FactTable}
    (hfacts : RenameStableFacts facts) {n m : Nat} {ρ : Fin n → Fin m}
    (hρ : Function.Injective ρ) (b : LambdaKappa n) :
    eagerKonWithFacts facts (b.rename ρ) = (eagerKonWithFacts facts b).rename ρ := by
  induction b with
  | bot | top => rfl
  | var | app | lam | kon =>
    change (facts.kon (rename ρ _)).getD (.kon (rename ρ _)) =
      rename ρ ((facts.kon _).getD (.kon _))
    rw [hfacts.kon ρ hρ]
    cases facts.kon _ <;> rfl
  | join l r ihl ihr =>
    simp only [rename, eagerKonWithFacts, ihl hρ, ihr hρ, joinConstantsWithFacts_rename hfacts hρ]

private theorem eagerLamWithFacts_rename {facts : FactTable}
    (hfacts : RenameStableFacts facts) {n m : Nat} {ρ : Fin n → Fin m}
    (hρ : Function.Injective ρ) (b : LambdaKappa (n + 1)) :
    eagerLamWithFacts facts (b.rename (liftRen ρ)) = (eagerLamWithFacts facts b).rename ρ := by
  have hnorm : ∀ (x : LambdaKappa (n + 1)),
      (facts.lam (x.rename (liftRen ρ))).getD (.lam (x.rename (liftRen ρ))) =
        ((facts.lam x).getD (.lam x)).rename ρ := by
    intro x
    rw [hfacts.lam ρ hρ x]
    cases facts.lam x <;> rfl
  rw [eagerLamWithFacts.eq_def, eagerLamWithFacts.eq_def]
  rw [varCount_zero_rename_liftRen hρ b]
  split
  · rw [← dropZero_rename, eagerKonWithFacts_rename hfacts hρ]
  · cases b with
    | join l r =>
      simp only [rename, eagerLamWithFacts_rename hfacts hρ l, eagerLamWithFacts_rename hfacts hρ r,
        joinConstantsWithFacts_rename hfacts hρ]
    | app f a =>
      cases a with
      | var v =>
        simp only [rename]
        have hv : (liftRen ρ v = 0) ↔ (v = 0) := by
          refine Fin.cases (by simp [liftRen]) (fun i => ?_) v
          exact ⟨fun h => (Fin.succ_ne_zero (ρ i) h).elim, fun h => (Fin.succ_ne_zero i h).elim⟩
        have hvc : varCount 0 (f.rename (liftRen ρ)) = varCount 0 f :=
          varCount_zero_rename_liftRen hρ f
        by_cases hcond : v = 0 ∧ varCount 0 f = 0
        · have hcond' : liftRen ρ v = 0 ∧ varCount 0 (f.rename (liftRen ρ)) = 0 :=
            ⟨hv.mpr hcond.1, hvc.trans hcond.2⟩
          rw [ite_eq_left hcond', ite_eq_left hcond, dropZero_rename]
        · have hcond' : ¬ (liftRen ρ v = 0 ∧ varCount 0 (f.rename (liftRen ρ)) = 0) :=
            fun hc => hcond ⟨hv.mp hc.1, hvc ▸ hc.2⟩
          rw [ite_eq_right hcond', ite_eq_right hcond]
          exact hnorm (.app f (.var v))
      | bot | top | app | join | kon | lam => exact hnorm _
    | var | bot | top | kon | lam => exact hnorm _

private theorem eagerAppRoot_val_rename {copy : {n : Nat} → LambdaKappa n → Bool}
    (hcopy : ∀ {n m} (ρ : Fin n → Fin m), Function.Injective ρ →
      ∀ t : LambdaKappa n, copy (t.rename ρ) = copy t)
    {n m : Nat} {ρ : Fin n → Fin m} (hρ : Function.Injective ρ)
    (g b : LambdaKappa n) :
    (eagerAppRoot copy (g.rename ρ) (b.rename ρ)).map Subtype.val =
      (eagerAppRoot copy g b).map (fun r => r.val.rename ρ) := by
  cases g with
  | bot | top | kon _ | var _ | app _ _ => rfl
  | join l r =>
    simp only [rename, eagerAppRoot, hcopy ρ hρ, isConst_rename]
    split <;> rfl
  | lam body =>
    simp only [rename, eagerAppRoot, varCount_zero_rename_liftRen hρ, hcopy ρ hρ]
    split
    · simp only [Option.map_some, substZero_rename]
    · cases body with
      | kon k => rfl
      | app l r =>
        simp only [rename, varCount_zero_rename_liftRen hρ]
        split
        · simp only [Option.map_some, rename, dropZero_rename]
        · split
          · simp only [Option.map_some, rename, dropZero_rename]
          · rfl
      | var | bot | top | join | lam => rfl

/-- Eager building with rename-stable facts and a rename-invariant copy policy
commutes with every injective renaming. -/
theorem EagerBuildWithFacts.rename {copy : {n : Nat} → LambdaKappa n → Bool}
    {facts : FactTable}
    (hcopy : ∀ {n m} (ρ : Fin n → Fin m), Function.Injective ρ →
      ∀ t : LambdaKappa n, copy (t.rename ρ) = copy t)
    (hfacts : RenameStableFacts facts)
    {n m : Nat} {ρ : Fin n → Fin m} (hρ : Function.Injective ρ)
    {t u : LambdaKappa n} (h : EagerBuildWithFacts copy facts t u) :
    EagerBuildWithFacts copy facts (t.rename ρ) (u.rename ρ) := by
  induction h generalizing m with
  | var v => exact .var (ρ v)
  | bot => exact .bot
  | top => exact .top
  | kon _ ih =>
    rw [← eagerKonWithFacts_rename hfacts hρ]
    exact .kon (ih hρ)
  | lam _ ih =>
    rw [← eagerLamWithFacts_rename hfacts hρ]
    exact .lam (ih (liftRen_injective hρ))
  | join _ _ ih₁ ih₂ =>
    rw [← joinConstantsWithFacts_rename hfacts hρ]
    exact .join (ih₁ hρ) (ih₂ hρ)
  | @appKeep k f a g b _ _ he hf ihf iha =>
    have he' : eagerAppRoot copy (g.rename ρ) (b.rename ρ) = none := by
      have hm := eagerAppRoot_val_rename hcopy hρ g b
      rw [he] at hm
      cases hroot : eagerAppRoot copy (g.rename ρ) (b.rename ρ) with
      | none => rfl
      | some r => simp [hroot] at hm
    have hf' : facts.app (g.rename ρ) (b.rename ρ) = none := by
      rw [hfacts.app ρ hρ g b, hf]
      rfl
    exact .appKeep (ihf hρ) (iha hρ) he' hf'
  | @appFact k f a g b r _ _ he hf ihf iha =>
    have he' : eagerAppRoot copy (g.rename ρ) (b.rename ρ) = none := by
      have hm := eagerAppRoot_val_rename hcopy hρ g b
      rw [he] at hm
      cases hroot : eagerAppRoot copy (g.rename ρ) (b.rename ρ) with
      | none => rfl
      | some r => simp [hroot] at hm
    have hf' : facts.app (g.rename ρ) (b.rename ρ) = some (r.rename ρ) := by
      rw [hfacts.app ρ hρ g b, hf]
      rfl
    exact .appFact (ihf hρ) (iha hρ) he' hf'
  | @appStep k f a g b out r _ _ he _ ihf iha ihr =>
    have hm := eagerAppRoot_val_rename hcopy hρ g b
    rw [he] at hm
    cases hroot : eagerAppRoot copy (g.rename ρ) (b.rename ρ) with
    | none => simp [hroot] at hm
    | some r' =>
      simp only [hroot, Option.map_some, Option.some.injEq] at hm
      exact .appStep (ihf hρ) (iha hρ) hroot (hm ▸ ihr hρ)

/-- Specialization of `EagerBuildWithFacts.rename` to de Bruijn shifting
(`Fin.succ`). -/
theorem EagerBuildWithFacts.shift {copy : {n : Nat} → LambdaKappa n → Bool}
    {facts : FactTable}
    (hcopy : ∀ {n m} (ρ : Fin n → Fin m), Function.Injective ρ →
      ∀ t : LambdaKappa n, copy (t.rename ρ) = copy t)
    (hfacts : RenameStableFacts facts)
    {n : Nat} {t u : LambdaKappa n} (h : EagerBuildWithFacts copy facts t u) :
    EagerBuildWithFacts copy facts (t.rename Fin.succ) (u.rename Fin.succ) :=
  h.rename hcopy hfacts fin_succ_injective

private theorem atomsOnly_rename {n m : Nat} (ρ : Fin n → Fin m) (t : LambdaKappa n) :
    atomsOnly (t.rename ρ) = atomsOnly t := by
  cases t <;> rfl

/-- Closed facts under `atomsOnly` commute with de Bruijn shifting. -/
theorem EagerBuildWithFacts.shift_closed_atoms (cf : ClosedFactTable)
    {n : Nat} {t u : LambdaKappa n} (h : EagerBuildWithFacts atomsOnly cf.toFactTable t u) :
    EagerBuildWithFacts atomsOnly cf.toFactTable (t.rename Fin.succ) (u.rename Fin.succ) :=
  h.shift (fun ρ _ t => atomsOnly_rename ρ t) cf.toFactTable_renameStable

/-- An open fact modeled on `APP(DELTA, APP(0, 0)) -> APP(APP(0, 0), APP(0, 0))`:
it matches index `0` directly rather than shifting with the binder scope. -/
def openDeltaFact : FactTable where
  app f a :=
    match f, a with
    | .lam (.app (.var i) (.var j)), .app (.var v) (.var w) =>
      if i = 0 ∧ j = 0 ∧ v.val = 0 ∧ w.val = 0 then
        some (.app (.app (.var v) (.var w)) (.app (.var v) (.var w)))
      else none
    | _, _ => none
  kon _ := none
  lam _ := none
  join _ _ := none

theorem openDeltaFact_sound : openDeltaFact.Sound where
  app {n f a r} h env := by
    cases f with
    | lam body =>
      cases body with
      | app x y =>
        cases x with
        | var i =>
          cases y with
          | var j =>
            cases a with
            | app u v =>
              cases u with
              | var v₁ =>
                cases v with
                | var v₂ =>
                  dsimp only [openDeltaFact] at h
                  split at h
                  · rename_i hc
                    obtain ⟨rfl, rfl, _, _⟩ := hc
                    cases h
                    exact denote_lam_apply env (.app (.var 0) (.var 0))
                      (denote env (.app (.var v₁) (.var v₂)))
                  · cases h
                | bot | top | app | join | lam | kon => cases h
              | bot | top | app | join | lam | kon => cases h
            | var | bot | top | join | lam | kon => cases h
          | bot | top | app | join | lam | kon => cases h
        | bot | top | app | join | lam | kon => cases h
      | var | bot | top | join | lam | kon => cases h
    | var | bot | top | app | join | kon => cases h
  kon h := by cases h
  lam h := by cases h
  join h := by cases h

private theorem EagerBuildWithFacts.delta_of_lam_none {copy : {n : Nat} → LambdaKappa n → Bool}
    {facts : FactTable}
    (hlam : ∀ {m}, facts.lam (.app (.var 0) (.var 0) : LambdaKappa (m + 1)) = none)
    (happ : ∀ {m}, facts.app (.var 0 : LambdaKappa (m + 1)) (.var 0) = none)
    (n : Nat) :
    EagerBuildWithFacts copy facts (delta : LambdaKappa n) delta := by
  have h : eagerLamWithFacts facts (.app (.var 0) (.var 0) : LambdaKappa (n + 1)) = delta := by
    rw [eagerLamWithFacts.eq_def]
    simp [varCount, delta, hlam]
  conv_rhs => rw [← h]
  exact .lam (.appKeep (copy := copy) (.var 0) (.var 0) rfl happ)

/-- Checked open-fact counterexample: `openDeltaFact` is semantically sound, fires
on `APP(delta, APP(0, 0))` at scope `1`, and fails to fire after shifting to
scope `2`, breaking shift-commutation of `EagerBuildWithFacts`. -/
theorem open_fact_breaks_shift_commutation :
    let t : LambdaKappa 1 := .app delta (.app (.var 0) (.var 0))
    let u : LambdaKappa 1 := .app (.app (.var 0) (.var 0)) (.app (.var 0) (.var 0))
    openDeltaFact.Sound ∧
    EagerBuildWithFacts atomsOnly openDeltaFact t u ∧
    EagerBuildWithFacts atomsOnly openDeltaFact (t.rename Fin.succ) (t.rename Fin.succ) ∧
    t.rename Fin.succ ≠ u.rename Fin.succ ∧
    ¬ EagerBuildWithFacts atomsOnly openDeltaFact (t.rename Fin.succ) (u.rename Fin.succ) ∧
    ¬ RenameStableFacts openDeltaFact := by
  dsimp only
  let t : LambdaKappa 1 := .app delta (.app (.var 0) (.var 0))
  let u : LambdaKappa 1 := .app (.app (.var 0) (.var 0)) (.app (.var 0) (.var 0))
  have hdelta : ∀ m, EagerBuildWithFacts atomsOnly openDeltaFact (delta : LambdaKappa m) delta :=
    fun m => .delta_of_lam_none rfl rfl m
  have hbuild0 : EagerBuildWithFacts atomsOnly openDeltaFact t u := by
    refine .appFact (hdelta 1) (.appKeep (.var 0) (.var 0) rfl rfl) ?_ ?_
    · rfl
    · rfl
  have hbuild1 :
      EagerBuildWithFacts atomsOnly openDeltaFact (t.rename Fin.succ) (t.rename Fin.succ) := by
    change EagerBuildWithFacts atomsOnly openDeltaFact
      (.app delta (.app (.var 1) (.var 1))) (.app delta (.app (.var 1) (.var 1)))
    refine .appKeep (hdelta 2) (.appKeep (.var 1) (.var 1) rfl rfl) ?_ ?_
    · rfl
    · rfl
  have hne : t.rename Fin.succ ≠ u.rename Fin.succ := by
    intro h
    cases h
  have hnotBuild :
      ¬ EagerBuildWithFacts atomsOnly openDeltaFact (t.rename Fin.succ) (u.rename Fin.succ) :=
    fun h => hne (hbuild1.deterministic h)
  have hnotStable : ¬ RenameStableFacts openDeltaFact := by
    intro hs
    have h := hs.app (Fin.succ : Fin 1 → Fin 2) fin_succ_injective delta
      (.app (.var 0) (.var 0))
    change openDeltaFact.app (delta : LambdaKappa 2) (.app (.var 1) (.var 1)) =
      (openDeltaFact.app (delta : LambdaKappa 1) (.app (.var 0) (.var 0))).map
        (rename Fin.succ) at h
    have hl : openDeltaFact.app (delta : LambdaKappa 2) (.app (.var 1) (.var 1)) = none := rfl
    have hr : openDeltaFact.app (delta : LambdaKappa 1) (.app (.var 0) (.var 0)) = some u := rfl
    rw [hl, hr] at h
    cases h
  exact ⟨openDeltaFact_sound, hbuild0, hbuild1, hne, hnotBuild, hnotStable⟩

/-! ## Termination counterexample for a sound closed expanding fact -/

/-- A closed expanding fact rewriting `APP(delta, delta)` to
`LAM(APP(APP(delta, delta), BOT))`, which is semantically equal to `BOT`. -/
def expandingOmegaClosed : ClosedFactTable where
  app f a :=
    match f, a with
    | .lam (.app (.var _) (.var _)), .lam (.app (.var _) (.var _)) =>
      some (.lam (.app (.app delta delta) .bot))
    | _, _ => none
  kon _ := none
  lam _ := none
  join _ _ := none

def expandingOmegaFact : FactTable := expandingOmegaClosed.toFactTable

private theorem fin1_eq_zero (i : Fin 1) : i = 0 :=
  Fin.ext (Nat.lt_one_iff.mp i.isLt)

theorem expandingOmegaClosed_sound : expandingOmegaClosed.Sound where
  app {f a r} h := by
    cases f with
    | lam bf =>
      cases bf with
      | app x₁ y₁ =>
        cases x₁ with
        | var i₁ =>
          cases y₁ with
          | var j₁ =>
            cases a with
            | lam ba =>
              cases ba with
              | app x₂ y₂ =>
                cases x₂ with
                | var i₂ =>
                  cases y₂ with
                  | var j₂ =>
                    rw [fin1_eq_zero i₁, fin1_eq_zero j₁, fin1_eq_zero i₂, fin1_eq_zero j₂]
                    cases h
                    have hbot : denote Fin.elim0 (.app delta delta : LambdaKappa 0) = ⊥ :=
                      (denote_delta_self Fin.elim0).trans Observation.Behavior.denote_bottom
                    apply Observation.Behavior.ext
                    intro x
                    change Observation.Behavior.app (denote Fin.elim0 (.app delta delta)) x = _
                    rw [hbot, Observation.Behavior.bot_apply, denote_lam_apply]
                    change ⊥ = Observation.Behavior.app
                      (denote (Fin.cases x Fin.elim0) (.app delta delta))
                      (denote (Fin.cases x Fin.elim0) .bot)
                    have hbot1 : denote (Fin.cases x Fin.elim0) (.bot : LambdaKappa 1) = ⊥ :=
                      Observation.Behavior.denote_bottom
                    rw [denote_delta_self, hbot1, Observation.Behavior.bot_apply]
                  | bot | top | app | join | lam | kon => cases h
                | bot | top | app | join | lam | kon => cases h
              | var | bot | top | join | lam | kon => cases h
            | var | bot | top | app | join | kon => cases h
          | bot | top | app | join | lam | kon => cases h
        | bot | top | app | join | lam | kon => cases h
      | var | bot | top | join | lam | kon => cases h
    | var | bot | top | app | join | kon => cases h
  kon h := by cases h
  lam h := by cases h
  join h := by cases h

theorem expandingOmegaFact_sound : expandingOmegaFact.Sound :=
  ClosedFactTable.toFactTable_sound expandingOmegaClosed_sound

theorem expandingOmegaFact_renameStable : RenameStableFacts expandingOmegaFact :=
  expandingOmegaClosed.toFactTable_renameStable

private theorem EagerBuildWithFacts.ne_expandingOmega_target
    {copy : {n : Nat} → LambdaKappa n → Bool}
    (hc : copy (delta : LambdaKappa 0) = false)
    {n : Nat} {t u : LambdaKappa n}
    (h : EagerBuildWithFacts copy expandingOmegaFact t u) :
    ∀ (hn : n = 0),
      hn ▸ t ≠ (.app (.app delta delta) .bot : LambdaKappa 0) := by
  have hdelta : EagerBuildWithFacts copy expandingOmegaFact (delta : LambdaKappa 0) delta :=
    .delta_of_lam_none rfl rfl 0
  have hc' : copy (.lam (.app (.var 0) (.var 0)) : LambdaKappa 0) = false := hc
  have hroot_omega : eagerAppRoot copy (delta : LambdaKappa 0) delta = none := by
    simp [eagerAppRoot, delta, varCount, hc']
  have hfact_omega : expandingOmegaFact.app (delta : LambdaKappa 0) delta =
      some (.lam (.app (.app delta delta) .bot)) := rfl
  have homega : EagerBuildWithFacts copy expandingOmegaFact
      (.app delta delta : LambdaKappa 0) (.lam (.app (.app delta delta) .bot)) :=
    .appFact hdelta hdelta hroot_omega hfact_omega
  have hstep_root :
      eagerAppRoot copy (.lam (.app (.app delta delta) .bot) : LambdaKappa 0) .bot =
        some ⟨(.app (.app delta delta) .bot : LambdaKappa 0),
          .beta (.inl (by decide))⟩ := by
    have hvc : varCount 0 (.app (.app delta delta) .bot : LambdaKappa 1) ≤ 1 := by decide
    have hsub : (.app (.app delta delta) .bot : LambdaKappa 1).substZero .bot =
        .app (.app delta delta) .bot := rfl
    simp [eagerAppRoot, hvc, hsub]
  induction h with
  | var | bot | top | kon | lam | join =>
    intro hn ht
    subst hn
    cases ht
  | appKeep hf ha he _ =>
    intro hn ht
    subst hn
    cases ht
    obtain rfl := hf.deterministic homega
    obtain rfl := ha.deterministic .bot
    rw [hstep_root] at he
    cases he
  | appFact hf ha he _ =>
    intro hn ht
    subst hn
    cases ht
    obtain rfl := hf.deterministic homega
    obtain rfl := ha.deterministic .bot
    rw [hstep_root] at he
    cases he
  | appStep hf ha he _ _ _ ihr =>
    intro hn ht
    subst hn
    cases ht
    obtain rfl := hf.deterministic homega
    obtain rfl := ha.deterministic .bot
    rw [hstep_root] at he
    cases he
    exact ihr rfl rfl

/-- Even a semantically sound, closed, rename-stable fact table can break
`EagerBuildWithFacts` termination on a join-free closed input under `atomsOnly`
(and any copy policy that does not copy `delta`). -/
theorem sound_closed_fact_breaks_termination :
    expandingOmegaFact.Sound ∧
    RenameStableFacts expandingOmegaFact ∧
    joinCount (.app (.app delta delta) .bot : LambdaKappa 0) = 0 ∧
    ∀ u : LambdaKappa 0,
      ¬ EagerBuildWithFacts atomsOnly expandingOmegaFact (.app (.app delta delta) .bot) u :=
  ⟨expandingOmegaFact_sound, expandingOmegaFact_renameStable, rfl,
    fun _ h => h.ne_expandingOmega_target rfl rfl rfl⟩

/-! ## Sufficient conditions for termination and positive fuel accounting -/

/-- A fact table is join-free-shrinking if every fact strictly decreases node
count and preserves join-freeness on join-free inputs. -/
structure FactTable.JoinFreeShrinking (facts : FactTable) : Prop where
  app : ∀ {n} {f a r : LambdaKappa n}, facts.app f a = some r →
    (joinCount f = 0 → joinCount a = 0 → joinCount r = 0) ∧ nodes r < nodes (.app f a)
  kon : ∀ {n} {b r : LambdaKappa n}, facts.kon b = some r →
    (joinCount b = 0 → joinCount r = 0) ∧ nodes r < nodes (.kon b)
  lam : ∀ {n} {b : LambdaKappa (n + 1)} {r : LambdaKappa n}, facts.lam b = some r →
    (joinCount b = 0 → joinCount r = 0) ∧ nodes r < nodes (.lam b)
  join : ∀ {n} {l r out : LambdaKappa n}, facts.join l r = some out →
    nodes out < nodes (.join l r)

theorem FactTable.empty_joinFreeShrinking : FactTable.empty.JoinFreeShrinking where
  app h := by cases h
  kon h := by cases h
  lam h := by cases h
  join h := by cases h

private def factBuildRank {n : Nat} (t : LambdaKappa n) : Nat × Nat :=
  (nodes t, lambdaBodyNodes t)

private def FactRankLE {n m : Nat} (t : LambdaKappa n) (u : LambdaKappa m) : Prop :=
  nodes t ≤ nodes u ∧ (nodes t = nodes u → lambdaBodyNodes t ≤ lambdaBodyNodes u)

private theorem FactRankLE.refl {n : Nat} (t : LambdaKappa n) : FactRankLE t t :=
  ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

private theorem FactRankLE.trans {n m k : Nat} {a : LambdaKappa n} {b : LambdaKappa m}
    {c : LambdaKappa k} (hab : FactRankLE a b) (hbc : FactRankLE b c) : FactRankLE a c := by
  obtain ⟨hn₁, hl₁⟩ := hab
  obtain ⟨hn₂, hl₂⟩ := hbc
  exact ⟨by omega, fun h => Nat.le_trans (hl₁ (by omega)) (hl₂ (by omega))⟩

private theorem FactRankLE.of_nodes_lt {n m : Nat} {a : LambdaKappa n} {b : LambdaKappa m}
    (h : nodes a < nodes b) : FactRankLE a b :=
  ⟨Nat.le_of_lt h, fun he => (Nat.ne_of_lt h he).elim⟩

private theorem FactRankLE.of_lt {n m : Nat} {a : LambdaKappa n} {b : LambdaKappa m}
    (h : Prod.Lex Nat.lt Nat.lt (factBuildRank a) (factBuildRank b)) : FactRankLE a b := by
  rw [Prod.lex_def] at h
  obtain h | ⟨hn, hl⟩ := h
  · exact .of_nodes_lt h
  · exact ⟨Nat.le_of_eq hn, fun _ => Nat.le_of_lt hl⟩

private theorem FactRankLE.lt_after {n m k : Nat} {a : LambdaKappa n} {b : LambdaKappa m}
    {c : LambdaKappa k} (h : FactRankLE b c)
    (hl : Prod.Lex Nat.lt Nat.lt (factBuildRank a) (factBuildRank b)) :
    Prod.Lex Nat.lt Nat.lt (factBuildRank a) (factBuildRank c) := by
  obtain ⟨hn, hs⟩ := h
  rw [Prod.lex_def] at hl ⊢
  change nodes a < nodes b ∨ nodes a = nodes b ∧ lambdaBodyNodes a < lambdaBodyNodes b at hl
  change nodes a < nodes c ∨ nodes a = nodes c ∧ lambdaBodyNodes a < lambdaBodyNodes c
  rcases hl with hl | ⟨he, hl⟩
  · exact .inl (by omega)
  · by_cases hh : nodes b = nodes c
    · exact .inr ⟨he.trans hh, Nat.lt_of_lt_of_le hl (hs hh)⟩
    · exact .inl (by omega)

private theorem FactRankLE.kon {n : Nat} {a b : LambdaKappa n}
    (h : FactRankLE a b) : FactRankLE (.kon a) (.kon b) := by
  obtain ⟨hn, hl⟩ := h
  change 1 + nodes a ≤ 1 + nodes b ∧
    (1 + nodes a = 1 + nodes b → lambdaBodyNodes a ≤ lambdaBodyNodes b)
  exact ⟨by omega, fun h => hl (by omega)⟩

private theorem FactRankLE.lam {n : Nat} {a b : LambdaKappa (n + 1)}
    (h : FactRankLE a b) : FactRankLE (.lam a) (.lam b) := by
  obtain ⟨hn, hl⟩ := h
  change 1 + nodes a ≤ 1 + nodes b ∧
    (1 + nodes a = 1 + nodes b → nodes a + lambdaBodyNodes a ≤ nodes b + lambdaBodyNodes b)
  exact ⟨by omega, fun h => Nat.add_le_add hn (hl (by omega))⟩

private theorem FactRankLE.app {n : Nat} {a b x y : LambdaKappa n}
    (h₁ : FactRankLE a b) (h₂ : FactRankLE x y) : FactRankLE (.app a x) (.app b y) := by
  obtain ⟨hn₁, hl₁⟩ := h₁
  obtain ⟨hn₂, hl₂⟩ := h₂
  change 1 + nodes a + nodes x ≤ 1 + nodes b + nodes y ∧
    (1 + nodes a + nodes x = 1 + nodes b + nodes y →
      lambdaBodyNodes a + lambdaBodyNodes x ≤ lambdaBodyNodes b + lambdaBodyNodes y)
  exact ⟨by omega, fun h => Nat.add_le_add (hl₁ (by omega)) (hl₂ (by omega))⟩

private theorem lambdaBodyNodes_rename_local {n m : Nat} (t : LambdaKappa n)
    (ρ : Fin n → Fin m) : lambdaBodyNodes (t.rename ρ) = lambdaBodyNodes t := by
  induction t generalizing m with
  | var | bot | top => rfl
  | kon b ih => exact ih ρ
  | lam b ih => simp only [rename, lambdaBodyNodes, nodes_rename, ih]
  | app f a ihf iha | join f a ihf iha => simp only [rename, lambdaBodyNodes, ihf, iha]

private theorem atom_shape_subst_local {n m : Nat} (t : LambdaKappa n)
    (σ : Fin n → LambdaKappa m)
    (h : ∀ v, nodes (σ v) = 1 ∧ lambdaBodyNodes (σ v) = 0) :
    nodes (t.subst σ) = nodes t ∧ lambdaBodyNodes (t.subst σ) = lambdaBodyNodes t := by
  induction t generalizing m with
  | var v => exact h v
  | bot | top => exact ⟨rfl, rfl⟩
  | kon b ih =>
    obtain ⟨hn, hl⟩ := ih σ h
    exact ⟨congrArg (1 + ·) hn, hl⟩
  | lam b ih =>
    have hlift : ∀ v, nodes (liftSub σ v) = 1 ∧ lambdaBodyNodes (liftSub σ v) = 0 := by
      intro v
      refine Fin.cases ⟨rfl, rfl⟩ (fun i => ?_) v
      change nodes ((σ i).rename Fin.succ) = 1 ∧
        lambdaBodyNodes ((σ i).rename Fin.succ) = 0
      rw [nodes_rename, lambdaBodyNodes_rename_local]
      exact h i
    obtain ⟨hn, hl⟩ := ih (liftSub σ) hlift
    exact ⟨congrArg (1 + ·) hn, congrArg₂ (· + ·) hn hl⟩
  | app f a ihf iha | join f a ihf iha =>
    obtain ⟨hfn, hfl⟩ := ihf σ h
    obtain ⟨han, hal⟩ := iha σ h
    exact ⟨congrArg₂ (fun x y => 1 + x + y) hfn han, congrArg₂ (· + ·) hfl hal⟩

private theorem lambdaBodyNodes_dropZero_local {n : Nat} (b : LambdaKappa (n + 1)) :
    lambdaBodyNodes b.dropZero = lambdaBodyNodes b := by
  unfold dropZero substZero
  exact (atom_shape_subst_local b _ (fun i => Fin.cases ⟨rfl, rfl⟩ (fun _ => ⟨rfl, rfl⟩) i)).2

private theorem nodes_dropZero_local {n : Nat} (b : LambdaKappa (n + 1)) :
    nodes b.dropZero = nodes b := by
  have h := nodes_substZero b (.bot : LambdaKappa n)
  change nodes b.dropZero = nodes b + varCount 0 b * (1 - 1) at h
  simpa using h

private theorem joinCount_dropZero_local {n : Nat} (b : LambdaKappa (n + 1)) :
    joinCount b.dropZero = joinCount b := by
  simp [dropZero, joinCount_substZero, joinCount]

private theorem rank_eagerKonWithFacts {facts : FactTable} (hsh : facts.JoinFreeShrinking)
    {n : Nat} (a : LambdaKappa n) (hj : joinCount a = 0) :
    joinCount (eagerKonWithFacts facts a) = 0 ∧ FactRankLE (eagerKonWithFacts facts a) (.kon a) := by
  have hnorm : ∀ (x : LambdaKappa n), joinCount x = 0 →
      joinCount ((facts.kon x).getD (.kon x)) = 0 ∧
        FactRankLE ((facts.kon x).getD (.kon x)) (.kon x) := by
    intro x hxj
    cases hk : facts.kon x with
    | none => exact ⟨hxj, .refl _⟩
    | some r =>
      obtain ⟨hrj, hrn⟩ := hsh.kon hk
      exact ⟨hrj hxj, .of_nodes_lt hrn⟩
  cases a with
  | bot | top =>
    exact ⟨rfl, .of_nodes_lt (show 1 < 2 from Nat.one_lt_succ_succ 0)⟩
  | var | kon | lam | app => exact hnorm _ hj
  | join _ _ => simp [joinCount] at hj

private theorem rank_eagerLamWithFacts {facts : FactTable} (hsh : facts.JoinFreeShrinking)
    {n : Nat} (a : LambdaKappa (n + 1)) (hj : joinCount a = 0) :
    joinCount (eagerLamWithFacts facts a) = 0 ∧ FactRankLE (eagerLamWithFacts facts a) (.lam a) := by
  have hnorm : ∀ (x : LambdaKappa (n + 1)), joinCount x = 0 →
      joinCount ((facts.lam x).getD (.lam x)) = 0 ∧
        FactRankLE ((facts.lam x).getD (.lam x)) (.lam x) := by
    intro x hxj
    cases hl : facts.lam x with
    | none => exact ⟨hxj, .refl _⟩
    | some r =>
      obtain ⟨hrj, hrn⟩ := hsh.lam hl
      exact ⟨hrj hxj, .of_nodes_lt hrn⟩
  rw [eagerLamWithFacts.eq_def]
  split
  · obtain ⟨hjk, hrk⟩ := rank_eagerKonWithFacts hsh a.dropZero ((joinCount_dropZero_local a).trans hj)
    refine ⟨hjk, hrk.trans ?_⟩
    change 1 + nodes a.dropZero ≤ 1 + nodes a ∧
      (1 + nodes a.dropZero = 1 + nodes a →
        lambdaBodyNodes a.dropZero ≤ nodes a + lambdaBodyNodes a)
    rw [nodes_dropZero_local, lambdaBodyNodes_dropZero_local]
    omega
  · cases a with
    | join _ _ => simp [joinCount] at hj
    | var | kon | lam | top | bot => exact hnorm _ hj
    | app f x =>
      cases x with
      | var v =>
        dsimp only
        split
        · refine ⟨?_, .of_nodes_lt ?_⟩
          · rw [joinCount_dropZero_local]
            simp only [joinCount] at hj
            omega
          · change nodes f.dropZero < 1 + (1 + nodes f + 1)
            rw [nodes_dropZero_local]
            omega
        · exact hnorm _ hj
      | bot | top | app | join | kon | lam => exact hnorm _ hj

private theorem atomsOnly_nodes_local {n : Nat} (a : LambdaKappa n) (h : atomsOnly a = true) :
    nodes a = 1 := by
  cases a with
  | var | bot | top => rfl
  | app | join | kon | lam => cases h

private theorem rank_joinFree_appStep_local {n : Nat} {f a r : LambdaKappa n}
    (h : EagerStep (fun t => atomsOnly t = true) (.app f a) r)
    (hj : joinCount (.app f a) = 0) :
    joinCount r = 0 ∧ Prod.Lex Nat.lt Nat.lt (factBuildRank r) (factBuildRank (.app f a)) := by
  cases h with
  | appBot | appTop =>
    refine ⟨rfl, .left _ _ ?_⟩
    have := nodes_pos a
    change 1 < 1 + 1 + nodes a
    omega
  | @appKon b a =>
    refine ⟨?_, .left _ _ ?_⟩
    · simp only [joinCount] at hj
      omega
    · change nodes r < 1 + (1 + nodes r) + nodes a
      omega
  | @beta b a h =>
    refine ⟨?_, .left _ _ (nodes_beta_lt (h.imp id (atomsOnly_nodes_local a)))⟩
    rw [joinCount_substZero]
    simp only [joinCount] at hj
    have hb : joinCount b = 0 := by omega
    have ha : joinCount a = 0 := by omega
    simp [hb, ha]
  | @betaKon b a =>
    refine ⟨hj, ?_⟩
    rw [Prod.lex_def]
    right
    change (1 + (1 + (1 + nodes b) + nodes a)) = (1 + (1 + (1 + nodes b)) + nodes a) ∧
      nodes b + lambdaBodyNodes b + lambdaBodyNodes a <
        1 + nodes b + lambdaBodyNodes b + lambdaBodyNodes a
    omega
  | @betaLeft f x a h =>
    refine ⟨?_, ?_⟩
    · simp only [joinCount, joinCount_dropZero_local] at *
      omega
    · rw [Prod.lex_def]
      right
      change 1 + (1 + (1 + nodes f) + nodes a) + nodes x.dropZero =
        1 + (1 + (1 + nodes f + nodes x)) + nodes a ∧
        nodes f + lambdaBodyNodes f + lambdaBodyNodes a + lambdaBodyNodes x.dropZero <
          1 + nodes f + nodes x + (lambdaBodyNodes f + lambdaBodyNodes x) + lambdaBodyNodes a
      rw [nodes_dropZero_local, lambdaBodyNodes_dropZero_local]
      omega
  | @betaRight f x a h =>
    refine ⟨?_, ?_⟩
    · simp only [joinCount, joinCount_dropZero_local] at *
      omega
    · rw [Prod.lex_def]
      right
      change 1 + nodes f.dropZero + (1 + (1 + nodes x) + nodes a) =
        1 + (1 + (1 + nodes f + nodes x)) + nodes a ∧
        lambdaBodyNodes f.dropZero + (nodes x + lambdaBodyNodes x + lambdaBodyNodes a) <
          1 + nodes f + nodes x + (lambdaBodyNodes f + lambdaBodyNodes x) + lambdaBodyNodes a
      rw [nodes_dropZero_local, lambdaBodyNodes_dropZero_local]
      omega
  | appJoin => simp [joinCount] at hj

private theorem buildWithFacts_atoms_joinFree_rank {facts : FactTable}
    (hsh : facts.JoinFreeShrinking) (rank : Nat × Nat) :
    ∀ {n : Nat} (t : LambdaKappa n), factBuildRank t = rank → joinCount t = 0 →
      ∃ u, EagerBuildWithFacts atomsOnly facts t u ∧ joinCount u = 0 ∧ FactRankLE u t := by
  induction rank using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction with
  | h rank ih =>
    intro n t hRank hj
    have build {m : Nat} (a : LambdaKappa m)
        (ha : Prod.Lex Nat.lt Nat.lt (factBuildRank a) (factBuildRank t)) (hj : joinCount a = 0) :
        ∃ u, EagerBuildWithFacts atomsOnly facts a u ∧ joinCount u = 0 ∧ FactRankLE u a :=
      ih (factBuildRank a) (hRank ▸ ha) a rfl hj
    cases t with
    | var v => exact ⟨.var v, .var v, rfl, .refl _⟩
    | bot => exact ⟨.bot, .bot, rfl, .refl _⟩
    | top => exact ⟨.top, .top, rfl, .refl _⟩
    | join _ _ => simp [joinCount] at hj
    | kon a =>
      obtain ⟨b, hb, hjb, hr⟩ := build a
        (.left _ _ (show nodes a < 1 + nodes a by omega)) hj
      obtain ⟨hjk, hrk⟩ := rank_eagerKonWithFacts hsh b hjb
      exact ⟨_, .kon hb, hjk, hrk.trans hr.kon⟩
    | lam a =>
      obtain ⟨b, hb, hjb, hr⟩ := build a
        (.left _ _ (show nodes a < 1 + nodes a by omega)) hj
      obtain ⟨hjl, hrl⟩ := rank_eagerLamWithFacts hsh b hjb
      exact ⟨_, .lam hb, hjl, hrl.trans hr.lam⟩
    | app f a =>
      change joinCount f + joinCount a = 0 at hj
      obtain ⟨g, hg, hjg, hgr⟩ := build f
        (.left _ _ (show nodes f < 1 + nodes f + nodes a by omega)) (by omega)
      obtain ⟨b, hb, hjb, hbr⟩ := build a
        (.left _ _ (show nodes a < 1 + nodes f + nodes a by omega)) (by omega)
      have he := hgr.app hbr
      cases hr : eagerAppRoot atomsOnly g b with
      | none =>
        cases hf : facts.app g b with
        | none => exact ⟨.app g b, .appKeep hg hb hr hf, by simp [joinCount, hjg, hjb], he⟩
        | some r =>
          obtain ⟨hrj, hrn⟩ := hsh.app hf
          exact ⟨r, .appFact hg hb hr hf, hrj hjg hjb, (FactRankLE.of_nodes_lt hrn).trans he⟩
      | some next =>
        have hz : joinCount (.app g b) = 0 := by simp [joinCount, hjg, hjb]
        obtain ⟨hn, hd⟩ := rank_joinFree_appStep_local next.property hz
        obtain ⟨out, ho, hjo, hor⟩ := build next.val (he.lt_after hd) hn
        exact ⟨out, .appStep hg hb hr ho, hjo, hor.trans ((FactRankLE.of_lt hd).trans he)⟩

/-- Every join-free input has a completed atoms-only eager build under any
join-free-shrinking fact table. -/
theorem eagerBuildWithFacts_atoms_joinFree {facts : FactTable} (hsh : facts.JoinFreeShrinking)
    {n : Nat} (t : LambdaKappa n) (h : joinCount t = 0) :
    ∃ u, EagerBuildWithFacts atomsOnly facts t u := by
  obtain ⟨u, hu, _, _⟩ := buildWithFacts_atoms_joinFree_rank hsh (factBuildRank t) t rfl h
  exact ⟨u, hu⟩

/-- Every fact target in `facts` has all internal applications suspended under
the given copy policy. -/
structure FactTable.SuspendedTargets (copy : {n : Nat} → LambdaKappa n → Bool)
    (facts : FactTable) : Prop where
  app : ∀ {n} {f a r : LambdaKappa n}, facts.app f a = some r → ApplicationsSuspended copy r
  kon : ∀ {n} {b r : LambdaKappa n}, facts.kon b = some r → ApplicationsSuspended copy r
  lam : ∀ {n} {b : LambdaKappa (n + 1)} {r : LambdaKappa n}, facts.lam b = some r →
    ApplicationsSuspended copy r
  join : ∀ {n} {l r out : LambdaKappa n}, facts.join l r = some out →
    ApplicationsSuspended copy out

theorem FactTable.empty_suspendedTargets (copy : {n : Nat} → LambdaKappa n → Bool) :
    FactTable.empty.SuspendedTargets copy where
  app h := by cases h
  kon h := by cases h
  lam h := by cases h
  join h := by cases h

private theorem atomsOnly_subst_of_var {n m : Nat} (t : LambdaKappa n)
    (σ : Fin n → LambdaKappa m) (hvar : ∀ v, 0 < varCount v t → ∃ w, σ v = .var w) :
    atomsOnly (t.subst σ) = atomsOnly t := by
  cases t with
  | var v =>
    obtain ⟨w, hw⟩ := hvar v (by simp [varCount])
    simp [subst, hw, atomsOnly]
  | bot | top | app | join | lam | kon => rfl

private theorem isConst_subst_of_var {n m : Nat} (t : LambdaKappa n)
    (σ : Fin n → LambdaKappa m) (hvar : ∀ v, 0 < varCount v t → ∃ w, σ v = .var w) :
    isConst (t.subst σ) = isConst t := by
  induction t generalizing m with
  | var v =>
    obtain ⟨w, hw⟩ := hvar v (by simp [varCount])
    simp [subst, hw, isConst]
  | bot | top | lam | kon | app => rfl
  | join a b iha ihb =>
    simp only [subst, isConst]
    rw [iha σ (fun v hv => hvar v (by simp only [varCount]; omega)),
      ihb σ (fun v hv => hvar v (by simp only [varCount]; omega))]

private theorem varCount_rename_miss {n m : Nat} (t : LambdaKappa n) (ρ : Fin n → Fin m)
    (w : Fin m) (hne : ∀ x, ρ x ≠ w) : varCount w (t.rename ρ) = 0 := by
  induction t generalizing m with
  | var x => simp [rename, varCount, (hne x).symm]
  | bot | top => rfl
  | app f a ihf iha | join f a ihf iha =>
    simp only [rename, varCount, ihf ρ w hne, iha ρ w hne]
  | kon b ih => exact ih ρ w hne
  | lam b ih =>
    apply ih (liftRen ρ) w.succ
    intro x
    refine Fin.cases (Fin.succ_ne_zero w).symm (fun j he => hne j (fin_succ_injective he)) x

private theorem varCount_subst_of_unique {n m : Nat} (t : LambdaKappa n)
    (τ : Fin n → LambdaKappa m) (v : Fin n) (v' : Fin m)
    (htv : τ v = .var v') (hne : ∀ u, u ≠ v → varCount v' (τ u) = 0) :
    varCount v' (t.subst τ) = varCount v t := by
  induction t generalizing m with
  | var w =>
    by_cases hw : v = w
    · subst hw
      simp [subst, htv, varCount]
    · have hzero := hne w (Ne.symm hw)
      simp [subst, varCount, hw, hzero]
  | bot | top => rfl
  | app f a ihf iha | join f a ihf iha =>
    simp only [subst, varCount, ihf τ v v' htv hne, iha τ v v' htv hne]
  | kon b ih => exact ih τ v v' htv hne
  | lam b ih =>
    change varCount v'.succ (b.subst (liftSub τ)) = varCount v.succ b
    apply ih (liftSub τ) v.succ v'.succ
    · simp [liftSub, htv, rename]
    · intro u
      refine Fin.cases (fun _ => ?_) (fun i hu => ?_) u
      · simp [liftSub, varCount, Fin.succ_ne_zero]
      · have hi : i ≠ v := fun he => hu (congrArg Fin.succ he)
        change varCount v'.succ ((τ i).rename Fin.succ) = 0
        rw [varCount_rename_of_injective fin_succ_injective v' (τ i)]
        exact hne i hi

private theorem varCount_zero_subst_liftSub_of_var {n m : Nat} (t : LambdaKappa (n + 1))
    (σ : Fin n → LambdaKappa m) :
    varCount 0 (t.subst (liftSub σ)) = varCount 0 t := by
  apply varCount_subst_of_unique t (liftSub σ) 0 0 rfl
  intro u
  refine Fin.cases (fun hu => (hu rfl).elim) (fun i _ => ?_) u
  exact varCount_rename_miss (σ i) Fin.succ 0 (fun x => Fin.succ_ne_zero x)

private theorem eagerAppRoot_atoms_subst_none {n m : Nat} {f a : LambdaKappa n}
    (σ : Fin n → LambdaKappa m)
    (hvarf : ∀ v, 0 < varCount v f → ∃ w, σ v = .var w)
    (hvara : ∀ v, 0 < varCount v a → ∃ w, σ v = .var w)
    (hn : eagerAppRoot atomsOnly f a = none) :
    eagerAppRoot atomsOnly (f.subst σ) (a.subst σ) = none := by
  cases f with
  | bot | top | kon _ => cases hn
  | var v =>
    obtain ⟨w, hw⟩ := hvarf v (by simp [varCount])
    rw [subst, hw]
    rfl
  | app _ _ => rfl
  | join l r =>
    have hvarl : ∀ v, 0 < varCount v l → ∃ w, σ v = .var w :=
      fun v hv => hvarf v (by simp only [varCount]; omega)
    have hvarr : ∀ v, 0 < varCount v r → ∃ w, σ v = .var w :=
      fun v hv => hvarf v (by simp only [varCount]; omega)
    have hcond : ¬ (atomsOnly a = true ∨ isConst l = true ∨ isConst r = true) := by
      intro hc
      simp only [eagerAppRoot, dite_eq_left hc] at hn
      cases hn
    have hcond' : ¬ (atomsOnly (a.subst σ) = true ∨ isConst (l.subst σ) = true ∨
        isConst (r.subst σ) = true) := by
      rwa [atomsOnly_subst_of_var a σ hvara, isConst_subst_of_var l σ hvarl,
        isConst_subst_of_var r σ hvarr]
    change (if h : atomsOnly (a.subst σ) = true ∨ isConst (l.subst σ) = true ∨
        isConst (r.subst σ) = true then _ else none) = none
    exact dite_eq_right hcond'
  | lam b =>
    have hcond : ¬ (varCount 0 b ≤ 1 ∨ atomsOnly a = true) := by
      intro hc
      simp only [eagerAppRoot, dite_eq_left hc] at hn
      cases hn
    have hcond' : ¬ (varCount 0 (b.subst (liftSub σ)) ≤ 1 ∨ atomsOnly (a.subst σ) = true) := by
      rwa [varCount_zero_subst_liftSub_of_var b σ, atomsOnly_subst_of_var a σ hvara]
    simp only [eagerAppRoot, dite_eq_right hcond] at hn
    simp only [subst, eagerAppRoot, dite_eq_right hcond']
    cases b with
    | kon _ => cases hn
    | bot | top | join _ _ | lam _ => rfl
    | var v =>
      exfalso
      apply hcond
      left
      simp only [varCount]
      split <;> decide
    | app l r =>
      have hr : varCount 0 r ≠ 0 := by
        intro h
        simp only [dite_eq_left h] at hn
        cases hn
      have hl : varCount 0 l ≠ 0 := by
        intro h
        simp only [dite_eq_right hr, dite_eq_left h] at hn
        cases hn
      have hr' : varCount 0 (r.subst (liftSub σ)) ≠ 0 := by
        rwa [varCount_zero_subst_liftSub_of_var]
      have hl' : varCount 0 (l.subst (liftSub σ)) ≠ 0 := by
        rwa [varCount_zero_subst_liftSub_of_var]
      simp only [subst, dite_eq_right hr', dite_eq_right hl']

private theorem applicationsSuspended_atoms_subst {n m : Nat} (t : LambdaKappa n)
    (σ : Fin n → LambdaKappa m)
    (hvar : ∀ v, 0 < varCount v t → ∃ w, σ v = .var w)
    (ht : ApplicationsSuspended atomsOnly t) :
    ApplicationsSuspended atomsOnly (t.subst σ) := by
  induction t generalizing m with
  | var v =>
    obtain ⟨w, hw⟩ := hvar v (by simp [varCount])
    simp [subst, hw, ApplicationsSuspended]
  | bot | top => trivial
  | kon b ih => exact ih σ hvar ht
  | lam b ih =>
    apply ih (liftSub σ) _ ht
    intro v
    refine Fin.cases (fun _ => ⟨0, rfl⟩) (fun i hv => ?_) v
    obtain ⟨w, hw⟩ := hvar i hv
    exact ⟨w.succ, by simp [liftSub, hw, rename]⟩
  | join l r ihl ihr =>
    exact ⟨ihl σ (fun v hv => hvar v (by simp only [varCount]; omega)) ht.1,
      ihr σ (fun v hv => hvar v (by simp only [varCount]; omega)) ht.2⟩
  | app f a ihf iha =>
    have hvarf : ∀ v, 0 < varCount v f → ∃ w, σ v = .var w :=
      fun v hv => hvar v (by simp only [varCount]; omega)
    have hvara : ∀ v, 0 < varCount v a → ∃ w, σ v = .var w :=
      fun v hv => hvar v (by simp only [varCount]; omega)
    exact ⟨ihf σ hvarf ht.1, iha σ hvara ht.2.1,
      eagerAppRoot_atoms_subst_none σ hvarf hvara ht.2.2⟩

private theorem applicationsSuspended_atoms_dropZero {n : Nat} {b : LambdaKappa (n + 1)}
    (hu : varCount 0 b = 0) (hb : ApplicationsSuspended atomsOnly b) :
    ApplicationsSuspended atomsOnly b.dropZero := by
  apply applicationsSuspended_atoms_subst b (Fin.cases .bot .var) _ hb
  intro v
  refine Fin.cases (fun hv => (Nat.ne_of_gt hv hu).elim) (fun i _ => ⟨i, rfl⟩) v

private theorem applicationsSuspended_joinConstantsWithFacts {facts : FactTable}
    (hsus : facts.SuspendedTargets atomsOnly) {n : Nat} {a b : LambdaKappa n}
    (ha : ApplicationsSuspended atomsOnly a) (hb : ApplicationsSuspended atomsOnly b) :
    ApplicationsSuspended atomsOnly (joinConstantsWithFacts facts a b) := by
  have hnorm : ∀ (x y : LambdaKappa n),
      ApplicationsSuspended atomsOnly x → ApplicationsSuspended atomsOnly y →
      ApplicationsSuspended atomsOnly ((facts.join x y).getD (.join x y)) := by
    intro x y hx hy
    cases hj : facts.join x y with
    | none => exact ⟨hx, hy⟩
    | some out => exact hsus.join hj
  cases a <;> cases b <;>
    first
    | exact ha
    | exact hb
    | exact hnorm _ _ ha hb

private theorem applicationsSuspended_eagerKonWithFacts {facts : FactTable}
    (hsus : facts.SuspendedTargets atomsOnly) {n : Nat} {b : LambdaKappa n}
    (hb : ApplicationsSuspended atomsOnly b) :
    ApplicationsSuspended atomsOnly (eagerKonWithFacts facts b) := by
  induction b with
  | bot | top => trivial
  | var | app | lam | kon =>
    dsimp only [eagerKonWithFacts]
    cases hk : facts.kon _ with
    | none => exact hb
    | some r => exact hsus.kon hk
  | join l r ihl ihr =>
    exact applicationsSuspended_joinConstantsWithFacts hsus (ihl hb.1) (ihr hb.2)

private theorem applicationsSuspended_eagerLamWithFacts {facts : FactTable}
    (hsus : facts.SuspendedTargets atomsOnly) {n : Nat} {b : LambdaKappa (n + 1)}
    (hb : ApplicationsSuspended atomsOnly b) :
    ApplicationsSuspended atomsOnly (eagerLamWithFacts facts b) := by
  have hnorm : ∀ (x : LambdaKappa (n + 1)), ApplicationsSuspended atomsOnly x →
      ApplicationsSuspended atomsOnly ((facts.lam x).getD (.lam x)) := by
    intro x hx
    cases hl : facts.lam x with
    | none => exact hx
    | some r => exact hsus.lam hl
  rw [eagerLamWithFacts.eq_def]
  split
  · rename_i hu
    exact applicationsSuspended_eagerKonWithFacts hsus (applicationsSuspended_atoms_dropZero hu hb)
  · cases b with
    | join l r =>
      exact applicationsSuspended_joinConstantsWithFacts hsus
        (applicationsSuspended_eagerLamWithFacts hsus hb.1)
        (applicationsSuspended_eagerLamWithFacts hsus hb.2)
    | app f a =>
      cases a with
      | var v =>
        dsimp only
        split
        · rename_i hc
          exact applicationsSuspended_atoms_dropZero hc.2 hb.1
        · exact hnorm _ hb
      | bot | top | app | join | kon | lam => exact hnorm _ hb
    | var | bot | top | kon | lam => exact hnorm _ hb

/-- If every fact target has suspended applications under `atomsOnly`, then
every completed `EagerBuildWithFacts atomsOnly facts` output has suspended
applications. -/
theorem EagerBuildWithFacts.applicationsSuspended_atoms {facts : FactTable}
    (hsus : facts.SuspendedTargets atomsOnly) {n : Nat} {t u : LambdaKappa n}
    (h : EagerBuildWithFacts atomsOnly facts t u) :
    ApplicationsSuspended atomsOnly u := by
  induction h with
  | var | bot | top => trivial
  | kon _ ih => exact applicationsSuspended_eagerKonWithFacts hsus ih
  | lam _ ih => exact applicationsSuspended_eagerLamWithFacts hsus ih
  | join _ _ ih₁ ih₂ => exact applicationsSuspended_joinConstantsWithFacts hsus ih₁ ih₂
  | appKeep _ _ he _ ihf iha => exact ⟨ihf, iha, he⟩
  | appFact _ _ _ hf => exact hsus.app hf
  | appStep _ _ _ _ _ _ ihr => exact ihr

/-- Fueled stepping whose post-step rebuild consults a constructor fact table. -/
def FueledStepWithFacts (w : Weights) (copy : {n : Nat} → LambdaKappa n → Bool)
    (facts : FactTable) (mode : StepMode) (budget : StepBudget)
    {n : Nat} (t u : LambdaKappa n) (fuel : Nat) : Prop :=
  ∃ p : StepPlan t, planStep w copy mode t = some p ∧
    budget.admits p ∧ EagerBuildWithFacts copy facts p.term u ∧
    complexity w u ≤ budget.maxComplexity ∧ fuel = p.cost

theorem FueledStepWithFacts.sound {w : Weights} {copy : {n : Nat} → LambdaKappa n → Bool}
    {facts : FactTable} (hfacts : facts.Sound) {mode : StepMode} {budget : StepBudget}
    {n : Nat} {t u : LambdaKappa n} {fuel : Nat}
    (h : FueledStepWithFacts w copy facts mode budget t u fuel) (env : Fin n → Behavior) :
    denote env t = denote env u := by
  obtain ⟨p, _, _, hbuild, _, _⟩ := h
  exact (p.sound env).trans (hbuild.sound hfacts env)

theorem FueledStepWithFacts.deterministic {w : Weights}
    {copy : {n : Nat} → LambdaKappa n → Bool} {facts : FactTable}
    {mode : StepMode} {b₁ b₂ : StepBudget} {n : Nat} {t u v : LambdaKappa n} {c₁ c₂ : Nat}
    (h₁ : FueledStepWithFacts w copy facts mode b₁ t u c₁)
    (h₂ : FueledStepWithFacts w copy facts mode b₂ t v c₂) :
    u = v ∧ c₁ = c₂ := by
  obtain ⟨p, hp, _, hu, _, rfl⟩ := h₁
  obtain ⟨q, hq, _, hv, _, rfl⟩ := h₂
  rw [hp] at hq
  cases hq
  exact ⟨hu.deterministic hv, rfl⟩

/-- Any fueled step from a term whose applications are suspended has strictly
positive fuel charge, regardless of the fact table used during rebuilding. -/
theorem FueledStepWithFacts.cost_pos_of_checkpoints {w : Weights}
    {copy : {n : Nat} → LambdaKappa n → Bool} {facts : FactTable}
    {mode : StepMode} {budget : StepBudget}
    (shiftFalse : ∀ {n} (a : LambdaKappa n), copy a = false → copy (a.rename Fin.succ) = false)
    {n : Nat} {t u : LambdaKappa n} {fuel : Nat} (ht : ApplicationsSuspended copy t)
    (h : FueledStepWithFacts w copy facts mode budget t u fuel) : 0 < fuel := by
  obtain ⟨p, hp, _, _, _, rfl⟩ := h
  exact planStep_cost_pos shiftFalse t ht mode p hp

/-- Under `atomsOnly` with suspended fact targets, rebuilding produces a
checkpointed term whose next fueled step charges positive fuel and again yields
a checkpointed output. -/
theorem FueledStepWithFacts.cost_pos_after_build_atoms {w : Weights} {facts : FactTable}
    (hsus : facts.SuspendedTargets atomsOnly) {mode : StepMode} {budget : StepBudget}
    {n : Nat} {t₀ t u : LambdaKappa n} {fuel : Nat}
    (hbuild : EagerBuildWithFacts atomsOnly facts t₀ t)
    (hstep : FueledStepWithFacts w atomsOnly facts mode budget t u fuel) :
    0 < fuel ∧ ApplicationsSuspended atomsOnly u := by
  have ht : ApplicationsSuspended atomsOnly t := hbuild.applicationsSuspended_atoms hsus
  have hpos : 0 < fuel :=
    hstep.cost_pos_of_checkpoints (fun a ha => (atomsOnly_rename Fin.succ a).trans ha) ht
  obtain ⟨_, _, _, hrebuild, _, _⟩ := hstep
  exact ⟨hpos, hrebuild.applicationsSuspended_atoms hsus⟩

end Hstar.LambdaKappa
