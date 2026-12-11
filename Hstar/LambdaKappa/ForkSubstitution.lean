module

public import Hstar.LambdaKappa.EagerConstructors

/-!
# One-fork substitution for binary joins

Traverse from left to right. The first non-copyable argument shared by both
children can spend one unit of fuel. Later shared copies are suspended as
explicit beta redexes. A lambda shifts the whole substitution before the
copy policy is consulted within its body.
-/

@[expose] public section

namespace Hstar.LambdaKappa

open Observation (Behavior)

/-- A raw substitution result and whether it spent its single fork token. -/
structure ForkResult (n : Nat) where
  term : LambdaKappa n
  paid : Bool

def ForkResult.cost {n : Nat} (r : ForkResult n) : Nat :=
  if r.paid then 1 else 0

/-- Suspend the replacement of one distinguished index. The other
replacements are renamed into the new binder scope. -/
def suspendSubst {n m : Nat} (v : Fin n) (σ : Fin n → LambdaKappa m) (t : LambdaKappa n) :
    LambdaKappa m :=
  .app (.lam (t.subst (fun i => if i = v then .var 0 else (σ i).rename Fin.succ))) (σ v)

theorem denote_suspendSubst {n m : Nat} (v : Fin n) (σ : Fin n → LambdaKappa m)
    (t : LambdaKappa n) (env : Fin m → Behavior) :
    denote env (suspendSubst v σ t) = denote env (t.subst σ) := by
  change Observation.Behavior.app
    (denote env (.lam (t.subst (fun i => if i = v then .var 0 else (σ i).rename Fin.succ))))
    (denote env (σ v)) = _
  rw [denote_lam_apply, denote_subst, denote_subst]
  congr 1
  funext i
  by_cases h : i = v
  · subst i
    rw [ite_eq_left rfl]
    rfl
  · rw [ite_eq_right h, denote_rename]
    rfl

/-- Whether the two children would both need a non-copyable argument. -/
def requiresFork (copy : {n : Nat} → LambdaKappa n → Bool)
    {n m : Nat} (v : Fin n) (σ : Fin n → LambdaKappa m) (l r : LambdaKappa n) : Bool :=
  decide (0 < varCount v l ∧ 0 < varCount v r) && !copy (σ v)

/-- Thread one fork token through two children, visiting the left child first. -/
def combineFork {n : Nat} (mk : LambdaKappa n → LambdaKappa n → LambdaKappa n)
    (suspended : LambdaKappa n) (fork permit : Bool) (l r : Bool → ForkResult n) : ForkResult n :=
  if fork && !permit then
    ⟨suspended, false⟩
  else
    let cont := permit && !fork
    let left := l cont
    let right := r (cont && !left.paid)
    ⟨mk left.term right.term, fork || left.paid || right.paid⟩

/-- Perform a scoped substitution with at most one paid binary fork.
The result is raw syntax suitable for rebuilding with `EagerBuild`. -/
def forkSubst (copy : {n : Nat} → LambdaKappa n → Bool) {n m : Nat}
    (v : Fin n) (σ : Fin n → LambdaKappa m) : LambdaKappa n → Bool → ForkResult m
  | .var i, _ => ⟨σ i, false⟩
  | .bot, _ => ⟨.bot, false⟩
  | .top, _ => ⟨.top, false⟩
  | .kon b, permit =>
    let res := forkSubst copy v σ b permit
    ⟨.kon res.term, res.paid⟩
  | .lam b, permit =>
    let res := forkSubst copy v.succ (liftSub σ) b permit
    ⟨.lam res.term, res.paid⟩
  | .app l r, permit =>
    combineFork .app (suspendSubst v σ (.app l r)) (requiresFork copy v σ l r) permit
      (forkSubst copy v σ l) (forkSubst copy v σ r)
  | .join l r, permit =>
    combineFork .join (suspendSubst v σ (.join l r)) (requiresFork copy v σ l r) permit
      (forkSubst copy v σ l) (forkSubst copy v σ r)

private theorem denote_combineFork {n : Nat} (env : Fin n → Behavior)
    (mk : LambdaKappa n → LambdaKappa n → LambdaKappa n)
    (operation : Behavior → Behavior → Behavior)
    (hmk : ∀ a b, denote env (mk a b) = operation (denote env a) (denote env b))
    (suspended s t : LambdaKappa n)
    (hs : denote env suspended = denote env (mk s t)) (fork permit : Bool)
    (l r : Bool → ForkResult n)
    (hl : ∀ p, denote env (l p).term = denote env s)
    (hr : ∀ p, denote env (r p).term = denote env t) :
    denote env (combineFork mk suspended fork permit l r).term = denote env (mk s t) := by
  unfold combineFork
  split
  · exact hs
  · simp only [hmk, hl, hr]

/-- Suspensions and partially traversed branches preserve the result of
unrestricted capture-avoiding substitution for every environment. -/
theorem denote_forkSubst (copy : {n : Nat} → LambdaKappa n → Bool) {n m : Nat}
    (v : Fin n) (σ : Fin n → LambdaKappa m) (t : LambdaKappa n) (permit : Bool)
    (env : Fin m → Behavior) :
    denote env (forkSubst copy v σ t permit).term = denote env (t.subst σ) := by
  induction t generalizing m permit with
  | var | bot | top => rfl
  | lam b ih =>
    apply Observation.Behavior.ext
    intro x
    simp only [forkSubst, subst, denote_lam_apply, ih]
  | kon b ih =>
    apply Observation.Behavior.ext
    intro x
    simp only [forkSubst, subst, denote_kon_apply, ih]
  | app l r ihl ihr =>
    simp only [forkSubst, subst]
    exact denote_combineFork env .app Observation.Behavior.app (fun _ _ => rfl) _ _ _
      (denote_suspendSubst v σ (.app l r) env) _ _ _ _
      (fun p => ihl v σ p env) (fun p => ihr v σ p env)
  | join l r ihl ihr =>
    simp only [forkSubst, subst]
    exact denote_combineFork env .join (· ⊔ ·) (denote_join env) _ _ _
      (denote_suspendSubst v σ (.join l r) env) _ _ _ _
      (fun p => ihl v σ p env) (fun p => ihr v σ p env)

private theorem combineFork_unpaid {n : Nat} (mk : LambdaKappa n → LambdaKappa n → LambdaKappa n)
    (suspended : LambdaKappa n) (fork : Bool) (l r : Bool → ForkResult n)
    (hl : (l false).paid = false) (hr : (r false).paid = false) :
    (combineFork mk suspended fork false l r).paid = false := by
  cases fork <;> simp [combineFork, hl, hr]

theorem forkSubst_unpaid (copy : {n : Nat} → LambdaKappa n → Bool) {n m : Nat}
    (v : Fin n) (σ : Fin n → LambdaKappa m) (t : LambdaKappa n) :
    (forkSubst copy v σ t false).paid = false := by
  induction t generalizing m with
  | var | bot | top => rfl
  | lam b ih => exact ih v.succ (liftSub σ)
  | kon b ih => exact ih v σ
  | app l r ihl ihr | join l r ihl ihr =>
    simp only [forkSubst]
    exact combineFork_unpaid _ _ _ _ _ (ihl v σ) (ihr v σ)

theorem ForkResult.cost_le_one {n : Nat} (r : ForkResult n) : r.cost ≤ 1 := by
  cases r with | mk _ paid => cases paid <;> simp [ForkResult.cost]

/-- A beta step takes the raw one-fork result through the eager constructor
layer. Semantic preservation is independent of the copy policy. -/
theorem denote_of_forkBeta_build {copy : {n : Nat} → LambdaKappa n → Bool}
    {n : Nat} (b : LambdaKappa (n + 1)) (a u : LambdaKappa n)
    (h : EagerBuild copy (forkSubst copy 0 (Fin.cases a .var) b true).term u)
    (env : Fin n → Behavior) :
    denote env (.app (.lam b) a) = denote env u := by
  rw [denote_beta, substZero, ← denote_forkSubst copy 0 (Fin.cases a LambdaKappa.var) b true env]
  exact h.sound env

/-- A paid application fork consumes exactly one unit, even if the
recursive substitution later encounters another fork. -/
theorem forkSubst_app_cost_of_shared (copy : {n : Nat} → LambdaKappa n → Bool)
    {n m : Nat} (v : Fin n) (σ : Fin n → LambdaKappa m)
    (l r : LambdaKappa n) (hl : 0 < varCount v l) (hr : 0 < varCount v r)
    (ha : copy (σ v) = false) :
    (forkSubst copy v σ (.app l r) true).cost = 1 := by
  simp [forkSubst, combineFork, requiresFork, hl, hr, ha, ForkResult.cost]


/-- If shifting never turns a denied copy into an allowed one, substituting
at least twice with a fresh token must encounter and charge a fork. -/
theorem forkSubst_paid_of_many (copy : {n : Nat} → LambdaKappa n → Bool)
    (shiftFalse : ∀ {n} (a : LambdaKappa n), copy a = false → copy (a.rename Fin.succ) = false)
    {n m : Nat} (v : Fin n) (σ : Fin n → LambdaKappa m) (t : LambdaKappa n)
    (hcopy : copy (σ v) = false) (hmany : 1 < varCount v t) :
    (forkSubst copy v σ t true).paid = true := by
  induction t generalizing m with
  | var i =>
    simp only [varCount] at hmany
    split at hmany <;> omega
  | bot | top => simp [varCount] at hmany
  | kon b ih => exact ih v σ hcopy hmany
  | lam b ih => exact ih v.succ (liftSub σ) (shiftFalse (σ v) hcopy) hmany
  | app l r ihl ihr | join l r ihl ihr =>
    have hh : 1 < varCount v l + varCount v r := hmany
    have hc := hcopy
    simp only [forkSubst, combineFork, requiresFork, hc]
    by_cases hl : 0 < varCount v l
    · by_cases hr : 0 < varCount v r
      · simp [hl, hr]
      · have hp := ihl v σ hcopy (by omega)
        simp [hl, hr, hp]
    · have hp := ihr v σ hcopy (by omega)
      have hlp : (forkSubst copy v σ l true).paid = false ∨
          (forkSubst copy v σ l true).paid = true :=
        (Bool.eq_false_or_eq_true _).symm
      rcases hlp with he | he <;> simp [hl, he, hp]

end Hstar.LambdaKappa
