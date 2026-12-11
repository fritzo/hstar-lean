module

public import Hstar.LambdaKappa.EagerDeterminism
public import Hstar.LambdaKappa.ForkSubstitution

/-!
# Budgeted steps for binary eager constructor trees

The planner schedules a raw step before consulting a budget. The published
step requires a complete eager build. Lockstep visits both children;
its fuel charge is their sum and the complexity check includes both
child peaks and the parent.
-/

@[expose] public section

namespace Hstar.LambdaKappa

open Observation (Behavior)

/-- Select a head traversal or a full traversal of a neutral spine. -/
inductive StepMode where
  | head
  | full

/-- A complete raw successor, its fork cost, its required entry allowance,
and the largest complexity of the planned intermediate results. The
allowance records entry gates at zero-cost children as well as charges. -/
structure StepPlan {n : Nat} (source : LambdaKappa n) where
  term : LambdaKappa n
  cost : Nat
  need : Nat
  peak : Nat
  sound : ∀ env : Fin n → Behavior, denote env source = denote env term

def StepPlan.idle {n : Nat} (w : Weights) (t : LambdaKappa n) : StepPlan t :=
  ⟨t, 0, 0, complexity w t, fun _ => rfl⟩

/-- Advance both planned children of a binary join. The combined allowances
cover their cumulative fuel and both of their complexity peaks. -/
def StepPlan.join {n : Nat} (w : Weights) {l r : LambdaKappa n}
    (pl : StepPlan l) (pr : StepPlan r) : StepPlan (.join l r) where
  term := .join pl.term pr.term
  cost := pl.cost + pr.cost
  need := max pl.need (pl.cost + pr.need)
  peak := max (complexity w (.join pl.term pr.term)) (max pl.peak pr.peak)
  sound env := by rw [denote_join, denote_join, pl.sound, pr.sound]

/-- Advance both sides of a lockstep application. -/
def StepPlan.app {n : Nat} (w : Weights) {f a : LambdaKappa n}
    (pf : StepPlan f) (pa : StepPlan a) : StepPlan (.app f a) where
  term := .app pf.term pa.term
  cost := pf.cost + pa.cost
  need := max pf.need (pf.cost + pa.need)
  peak := max (complexity w (.app pf.term pa.term)) (max pf.peak pa.peak)
  sound env :=
    congrArg₂ Observation.Behavior.app (pf.sound env) (pa.sound env)

def StepPlan.kon {n : Nat} (w : Weights) {b : LambdaKappa n}
    (p : StepPlan b) : StepPlan (.kon b) where
  term := .kon p.term
  cost := p.cost
  need := max 1 p.need
  peak := max (complexity w (.kon p.term)) p.peak
  sound env := Observation.Behavior.ext fun x => by
    rw [denote_kon_apply, denote_kon_apply, p.sound]

def StepPlan.lam {n : Nat} (w : Weights) {b : LambdaKappa (n + 1)}
    (p : StepPlan b) : StepPlan (.lam b) where
  term := .lam p.term
  cost := p.cost
  need := max 1 p.need
  peak := max (complexity w (.lam p.term)) p.peak
  sound env := Observation.Behavior.ext fun x => by
    rw [denote_lam_apply, denote_lam_apply, p.sound]

def StepPlan.beta {n : Nat} (w : Weights) (copy : {n : Nat} → LambdaKappa n → Bool)
    (body : LambdaKappa (n + 1)) (a : LambdaKappa n) : StepPlan (.app (.lam body) a) :=
  let res := forkSubst copy 0 (Fin.cases a .var) body true
  ⟨res.term, res.cost, 1, complexity w res.term, fun env => by
    rw [denote_beta, substZero]
    exact (denote_forkSubst copy 0 (Fin.cases a LambdaKappa.var) body true env).symm⟩

def StepPlan.distribute {n : Nat} (w : Weights) (l r a : LambdaKappa n) :
    StepPlan (.app (.join l r) a) :=
  let out := LambdaKappa.join (.app l a) (.app r a)
  ⟨out, 1, 1, max (complexity w out) (max (complexity w (.app l a)) (complexity w (.app r a))),
    fun env => (EagerStep.appJoin (canCopy := fun _ => True) (.inl trivial)).sound env⟩

def combinePlans {n : Nat} (w : Weights) {l r out : LambdaKappa n}
    (combine : StepPlan l → StepPlan r → StepPlan out)
    (pl : Option (StepPlan l)) (pr : Option (StepPlan r)) : Option (StepPlan out) :=
  if pl.isNone && pr.isNone then none
  else some (combine (pl.getD (StepPlan.idle w l)) (pr.getD (StepPlan.idle w r)))

/-- Plan one traversal of a binary tree of constructor results. Beta and
application of a join are root steps. A full traversal visits both sides
of a neutral application, whereas head traversal leaves a neutral spine
alone. A join visits both branches. The resulting syntax is rebuilt once
before publication. -/
def planStep (w : Weights) (copy : {n : Nat} → LambdaKappa n → Bool) (mode : StepMode)
    {n : Nat} (t : LambdaKappa n) : Option (StepPlan t) :=
  match t with
  | .bot | .top | .var _ => none
  | .lam b => (planStep w copy mode b).map (StepPlan.lam w)
  | .kon b => (planStep w copy mode b).map (StepPlan.kon w)
  | .join l r =>
    combinePlans w (StepPlan.join w) (planStep w copy mode l) (planStep w copy mode r)
  | .app (.lam b) a => some (StepPlan.beta w copy b a)
  | .app (.join l r) a => some (StepPlan.distribute w l r a)
  | .app f a =>
    if isHeadNormal f then
      match mode with
      | .head => none
      | .full =>
        combinePlans w (StepPlan.app w) (planStep w copy mode f) (planStep w copy mode a)
    else
      (planStep w copy mode f).map (fun pf => StepPlan.app w pf (StepPlan.idle w a))
termination_by structural t

structure StepBudget where
  fuel : Nat
  maxComplexity : Nat

/-- The fuel allowance gates entry and then covers the exact cost. -/
def StepBudget.admits {n : Nat} (b : StepBudget) {t : LambdaKappa n} (p : StepPlan t) : Prop :=
  0 < b.fuel ∧ p.cost ≤ b.fuel ∧ p.need ≤ b.fuel ∧ p.peak ≤ b.maxComplexity

/-- Both children and their combined result must fit before a join
schedule can publish. This also checks the nonzero entry allowance. -/
theorem StepBudget.admits_join_iff {n : Nat} (w : Weights) (b : StepBudget)
    {l r : LambdaKappa n} (pl : StepPlan l) (pr : StepPlan r) :
    b.admits (StepPlan.join w pl pr) ↔
      0 < b.fuel ∧ pl.cost + pr.cost ≤ b.fuel ∧
        (pl.need ≤ b.fuel ∧ pl.cost + pr.need ≤ b.fuel) ∧
        complexity w (.join pl.term pr.term) ≤ b.maxComplexity ∧
          pl.peak ≤ b.maxComplexity ∧ pr.peak ≤ b.maxComplexity := by
  simp only [admits, StepPlan.join, Nat.max_le]

theorem StepBudget.admits_app_iff {n : Nat} (w : Weights) (b : StepBudget)
    {f a : LambdaKappa n} (pf : StepPlan f) (pa : StepPlan a) :
    b.admits (StepPlan.app w pf pa) ↔
      0 < b.fuel ∧ pf.cost + pa.cost ≤ b.fuel ∧
        (pf.need ≤ b.fuel ∧ pf.cost + pa.need ≤ b.fuel) ∧
        complexity w (.app pf.term pa.term) ≤ b.maxComplexity ∧
          pf.peak ≤ b.maxComplexity ∧ pa.peak ≤ b.maxComplexity := by
  simp only [admits, StepPlan.app, Nat.max_le]

/-- Publish the whole planned step after a completed eager rebuild and all
budget checks. Fuel is the charge, rather than the remaining allowance. -/
def FueledStep (w : Weights) (copy : {n : Nat} → LambdaKappa n → Bool)
    (mode : StepMode) (budget : StepBudget) {n : Nat} (t u : LambdaKappa n) (fuel : Nat) : Prop :=
  ∃ p : StepPlan t, planStep w copy mode t = some p ∧
    budget.admits p ∧ EagerBuild copy p.term u ∧ complexity w u ≤ budget.maxComplexity ∧ fuel = p.cost

theorem FueledStep.deterministic {w : Weights} {copy : {n : Nat} → LambdaKappa n → Bool}
    {mode : StepMode} {b₁ b₂ : StepBudget} {n : Nat} {t u v : LambdaKappa n} {c₁ c₂ : Nat}
    (h₁ : FueledStep w copy mode b₁ t u c₁) (h₂ : FueledStep w copy mode b₂ t v c₂) :
    u = v ∧ c₁ = c₂ := by
  obtain ⟨p, hp, _, hu, _, rfl⟩ := h₁
  obtain ⟨q, hq, _, hv, _, rfl⟩ := h₂
  rw [hp] at hq
  cases hq
  exact ⟨hu.deterministic hv, rfl⟩

theorem FueledStep.sound {w : Weights} {copy : {n : Nat} → LambdaKappa n → Bool}
    {mode : StepMode} {budget : StepBudget} {n : Nat} {t u : LambdaKappa n} {fuel : Nat}
    (h : FueledStep w copy mode budget t u fuel) (env : Fin n → Behavior) :
    denote env t = denote env u := by
  obtain ⟨p, _, _, hbuild, _, _⟩ := h
  exact (p.sound env).trans (hbuild.sound env)


/-- A root join distribution has a positive charge before rebuilding. -/
theorem FueledStep.joinHead_cost {w : Weights} {copy : {n : Nat} → LambdaKappa n → Bool}
    {mode : StepMode} {budget : StepBudget} {n : Nat} {l r a u : LambdaKappa n} {c : Nat}
    (h : FueledStep w copy mode budget (.app (.join l r) a) u c) : c = 1 := by
  obtain ⟨p, hp, _, _, _, rfl⟩ := h
  change some (StepPlan.distribute w l r a) = some p at hp
  cases hp
  rfl

/-- A selected beta with a shared and non-copyable root application
argument spends its one token. -/
theorem FueledStep.betaApp_cost_of_shared {w : Weights}
    {copy : {n : Nat} → LambdaKappa n → Bool} {mode : StepMode} {budget : StepBudget}
    {n : Nat} {l r : LambdaKappa (n + 1)} {a u : LambdaKappa n} {c : Nat}
    (hl : 0 < varCount 0 l) (hr : 0 < varCount 0 r) (ha : copy a = false)
    (h : FueledStep w copy mode budget (.app (.lam (.app l r)) a) u c) : c = 1 := by
  obtain ⟨p, hp, _, _, _, rfl⟩ := h
  change some (StepPlan.beta w copy (.app l r) a) = some p at hp
  cases hp
  let σ : Fin (n + 1) → LambdaKappa n := Fin.cases a LambdaKappa.var
  have hσ : copy (σ 0) = false := ha
  exact forkSubst_app_cost_of_shared copy 0 σ l r hl hr hσ

/-- The self-application of the duplicator may be replaced by bottom. Its
compiled meaning is the standard self-application of the diagonal. -/
theorem denote_delta_self {n : Nat} (env : Fin n → Behavior) :
    denote env (.app delta delta) = denote env .bot := by
  have he : denote env (delta : LambdaKappa n) = (Algebra.denote Term.diagonal : Behavior) := by
    apply Observation.Behavior.ext
    intro x
    change Observation.Behavior.app (denote env (.lam (.app (.var 0) (.var 0)))) x = _
    rw [denote_lam_apply]
    change Observation.Behavior.app x x = _
    have hd : Algebra.app (Algebra.denote Term.diagonal : Behavior) x =
        Algebra.app x x := by
      unfold Term.diagonal
      change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .s : Behavior)
        (Algebra.denote .identity)) (Algebra.denote .identity)) x = _
      rw [Algebra.s_apply, Algebra.identity_apply]
    exact hd.symm
  change Observation.Behavior.app (denote env delta) (denote env delta) = denote env .bot
  rw [he]
  rfl


/-- Every application below this term is a neutral application or an
explicit checkpoint for the given eager selector. -/
def ApplicationsSuspended (copy : {n : Nat} → LambdaKappa n → Bool) {n : Nat} :
    LambdaKappa n → Prop
  | .var _ | .bot | .top => True
  | .lam b => ApplicationsSuspended copy b
  | .kon b => ApplicationsSuspended copy b
  | .join l r => ApplicationsSuspended copy l ∧ ApplicationsSuspended copy r
  | .app f a => ApplicationsSuspended copy f ∧ ApplicationsSuspended copy a ∧
      eagerAppRoot copy f a = none

private theorem combinePlans_cost_pos {n : Nat} {l r out : LambdaKappa n} (w : Weights)
    (combine : StepPlan l → StepPlan r → StepPlan out)
    (hc : ∀ a b, (combine a b).cost = a.cost + b.cost)
    {pl : Option (StepPlan l)} {pr : Option (StepPlan r)} {p : StepPlan out}
    (hl : ∀ q, pl = some q → 0 < q.cost) (hr : ∀ q, pr = some q → 0 < q.cost)
    (h : combinePlans w combine pl pr = some p) : 0 < p.cost := by
  cases pl with
  | none =>
    cases pr with
    | none => cases h
    | some q =>
      have hq := hr q rfl
      cases h
      rw [hc]
      exact Nat.lt_of_lt_of_le hq (Nat.le_add_left ..)
  | some q =>
    have hq := hl q rfl
    cases h
    rw [hc]
    exact Nat.lt_of_lt_of_le hq (Nat.le_add_right ..)

private theorem mapPlan_cost_pos {n m : Nat} {t : LambdaKappa n} {u : LambdaKappa m}
    (f : StepPlan t → StepPlan u) (hf : ∀ q, (f q).cost = q.cost)
    {p : Option (StepPlan t)} {q : StepPlan u}
    (hp : ∀ r, p = some r → 0 < r.cost) (h : p.map f = some q) : 0 < q.cost := by
  cases p with
  | none => cases h
  | some r =>
    have hr := hp r rfl
    cases h
    rwa [hf]

private theorem appPlan_cost_pos {n : Nat} {f a : LambdaKappa n} (w : Weights) (mode : StepMode)
    {pf : Option (StepPlan f)} {pa : Option (StepPlan a)} {p : StepPlan (.app f a)}
    (hf : ∀ q, pf = some q → 0 < q.cost) (ha : ∀ q, pa = some q → 0 < q.cost)
    (h : (if isHeadNormal f then
      match mode with
      | .head => none
      | .full => combinePlans w (StepPlan.app w) pf pa
    else pf.map (fun q => StepPlan.app w q (StepPlan.idle w a))) = some p) : 0 < p.cost := by
  split at h
  · cases mode with
    | head => cases h
    | full => exact combinePlans_cost_pos w _ (fun _ _ => rfl) hf ha h
  · exact mapPlan_cost_pos (fun q => StepPlan.app w q (StepPlan.idle w a))
      (fun _ => Nat.add_zero _) hf h

private theorem StepPlan.beta_cost_of_checkpoint {w : Weights}
    {copy : {n : Nat} → LambdaKappa n → Bool}
    (shiftFalse : ∀ {n} (a : LambdaKappa n), copy a = false → copy (a.rename Fin.succ) = false)
    {n : Nat} {body : LambdaKappa (n + 1)} {a : LambdaKappa n}
    (hn : eagerAppRoot copy (.lam body) a = none) : (StepPlan.beta w copy body a).cost = 1 := by
  have hno : ¬ (varCount 0 body ≤ 1 ∨ copy a = true) := by
    intro hh
    simp [eagerAppRoot, hh] at hn
  have hmany : 1 < varCount 0 body := Nat.lt_of_not_ge (fun hh => hno (.inl hh))
  have hcopy : copy a = false := (Bool.eq_false_or_eq_true _).resolve_left (fun hh => hno (.inr hh))
  let σ : Fin (n + 1) → LambdaKappa n := Fin.cases a LambdaKappa.var
  have hs : copy (σ 0) = false := hcopy
  have hpaid := forkSubst_paid_of_many copy shiftFalse 0 σ body hs hmany
  change (forkSubst copy 0 σ body true).cost = 1
  simp [ForkResult.cost, hpaid]

/-- Such an input cannot yield a zero-charge successful traversal. The
hypotheses concern the input checkpoints and the shift behavior of the
policy. They do not presume closure of these checkpoints under rebuilding. -/
theorem planStep_cost_pos {w : Weights} {copy : {n : Nat} → LambdaKappa n → Bool}
    (shiftFalse : ∀ {n} (a : LambdaKappa n), copy a = false → copy (a.rename Fin.succ) = false)
    {n : Nat} (t : LambdaKappa n) (ht : ApplicationsSuspended copy t) (mode : StepMode)
    (p : StepPlan t) (hp : planStep w copy mode t = some p) : 0 < p.cost := by
  induction t with
  | var | bot | top => cases hp
  | lam b ih => exact mapPlan_cost_pos (StepPlan.lam w) (fun _ => rfl) (ih ht) hp
  | kon b ih => exact mapPlan_cost_pos (StepPlan.kon w) (fun _ => rfl) (ih ht) hp
  | join l r ihl ihr =>
    exact combinePlans_cost_pos w _ (fun _ _ => rfl) (ihl ht.1) (ihr ht.2) hp
  | app f a ihf iha =>
    have hf := ihf ht.1
    have ha := iha ht.2.1
    have hn := ht.2.2
    cases f with
    | bot | top | kon => cases hn
    | lam b =>
      change some (StepPlan.beta w copy b a) = some p at hp
      cases hp
      rw [StepPlan.beta_cost_of_checkpoint shiftFalse hn]
      exact Nat.zero_lt_succ _
    | join l r =>
      change some (StepPlan.distribute w l r a) = some p at hp
      cases hp
      exact Nat.zero_lt_succ _
    | var | app => exact appPlan_cost_pos w mode hf ha hp

theorem FueledStep.cost_pos_of_checkpoints {w : Weights}
    {copy : {n : Nat} → LambdaKappa n → Bool} {mode : StepMode} {budget : StepBudget}
    (shiftFalse : ∀ {n} (a : LambdaKappa n), copy a = false → copy (a.rename Fin.succ) = false)
    {n : Nat} {t u : LambdaKappa n} {fuel : Nat} (ht : ApplicationsSuspended copy t)
    (h : FueledStep w copy mode budget t u fuel) : 0 < fuel := by
  obtain ⟨p, hp, _, _, _, rfl⟩ := h
  exact planStep_cost_pos shiftFalse t ht mode p hp

/-- With a cap charging one for index zero and two for index one, dropping
an unused binder can enable a previously suspended application. The
binary model's raw index drop leaves a zero-charge step for the planner. -/
theorem capped_dropZero_enables_beta :
    let w : Weights := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
    ∃ t u v : LambdaKappa 1,
      EagerBuild (cappedAffineCopy w 1) t u ∧
      ¬ ApplicationsSuspended (cappedAffineCopy w 1) u ∧
      FueledStep w (cappedAffineCopy w 1) .full ⟨1, 16⟩ u v 0 ∧ nodes v < nodes u := by
  dsimp only
  let w : Weights := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
  let body : LambdaKappa 2 := .app delta (.var 1)
  let out : LambdaKappa 1 := .kon (.app delta (.var 0))
  let next : LambdaKappa 1 := .kon (.app (.var 0) (.var 0))
  have hbody : EagerBuild (cappedAffineCopy w 1) body body :=
    .appKeep (.delta _ 2) (.var 1) rfl
  have he : eagerLam body = out := by
    rw [eagerLam.eq_def]
    have hzero : varCount 0 body = 0 := rfl
    rw [ite_eq_left hzero]
    rfl
  have h₁ : EagerBuild (cappedAffineCopy w 1) (.lam body) out :=
    he ▸ .lam hbody
  have hApp : eagerAppRoot (cappedAffineCopy w 1) (delta : LambdaKappa 1) (.var 0) =
      some ⟨.app (.var 0) (.var 0), .beta (.inr rfl)⟩ := rfl
  have h₂ : ¬ ApplicationsSuspended (cappedAffineCopy w 1) out := by
    intro h
    have hh : eagerAppRoot (cappedAffineCopy w 1) (delta : LambdaKappa 1) (.var 0) = none :=
      h.2.2
    rw [hApp] at hh
    cases hh
  have h₃ : FueledStep w (cappedAffineCopy w 1) .full ⟨1, 16⟩ out next 0 := by
    let p := StepPlan.kon w (StepPlan.beta w (cappedAffineCopy w 1)
      (.app (.var 0) (.var 0)) (.var 0 : LambdaKappa 1))
    have hbudget : (⟨1, 16⟩ : StepBudget).admits p := by
      change 0 < 1 ∧ 0 ≤ 1 ∧ 1 ≤ 1 ∧ 4 ≤ 16
      decide
    have hnext : EagerBuild (cappedAffineCopy w 1) p.term next :=
      .kon (.appKeep (.var 0) (.var 0) rfl)
    exact ⟨p, rfl, hbudget, hnext, by change 4 ≤ 16; decide, rfl⟩
  exact ⟨.lam body, out, next, h₁, h₂, h₃, by change 4 < 7; decide⟩

end Hstar.LambdaKappa
