module

public import Hstar.Projection.Quotient

/-! # Terms with de Bruijn indices and explicit substitution

The two translations either retain substitutions as membership formulas
or push them through the term to variables. Both give the same value.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.CIC
variable {n m : ℕ}

/-- Scope includes the universe and choice slots of the context. -/
inductive Raw : ℕ → Type where
  | var {n : ℕ} (i : Fin n) : Raw n
  | prop {n : ℕ} : Raw n
  | nil {n : ℕ} : Raw n
  | succ {n : ℕ} (x : Raw n) : Raw n
  | cons {n : ℕ} (a t : Raw n) : Raw n
  | data {n : ℕ} (k : Kind) (d : Raw n) : Raw n
  | recur {n : ℕ} (k : Kind) (d z s x : Raw n) : Raw n
  | pi {n : ℕ} (a : Raw n) (b : Raw (n + 1)) : Raw n
  | lam {n : ℕ} (a : Raw n) (t : Raw (n + 1)) : Raw n
  | app {n : ℕ} (f x : Raw n) : Raw n
  | all {n : ℕ} (a : Raw n) (b : Raw (n + 1)) : Raw n
  | eq {n : ℕ} (x y : Raw n) : Raw n
  | nonempty {n : ℕ} (a : Raw n) : Raw n
  | quot {n : ℕ} (d r : Raw n) : Raw n
  | classOf {n : ℕ} (d r x : Raw n) : Raw n
  | ren {n m : ℕ} (t : Raw n) (r : Fin n → Fin m) : Raw m
  | inst {n : ℕ} (t : Raw (n + 1)) (x : Raw n) : Raw n

namespace Raw

def wk (t : Raw n) := t.ren Fin.succ

def under (t : Raw (n + 1)) := t.ren (Hstar.Membership.lift Fin.succ)

def emit : {n : ℕ} → Raw n → Exp n
  | _, .var i => .var i
  | _, .prop => .prop
  | _, .nil => .nil
  | _, .succ x => .succ x.emit
  | _, .cons a t => .cons a.emit t.emit
  | _, .data k d => .data k d.emit
  | _, .recur k d z s x => .recur k d.emit z.emit s.emit x.emit
  | _, .pi a b => .pi a.emit b.emit
  | _, .lam a t => .lam a.emit t.emit
  | _, .app f x => .app f.emit x.emit
  | _, .all a b => .all a.emit b.emit
  | _, .eq x y => .eq x.emit y.emit
  | _, .nonempty a => .nonempty a.emit
  | _, .quot d r => .quot d.emit r.emit
  | _, .classOf d r x => .classOf d.emit r.emit x.emit
  | _, .ren t r => t.emit.ren r
  | _, .inst t x => t.emit.inst x.emit

def lift (σ : Fin n → Exp m) : Fin (n + 1) → Exp (m + 1) :=
  Fin.cases (Exp.var 0) (fun i => (σ i).wk)

def expand : {n m : ℕ} → Raw n → (Fin n → Exp m) → Exp m
  | _, _, .var i, σ => σ i
  | _, _, .prop, _ => .prop
  | _, _, .nil, _ => .nil
  | _, _, .succ x, σ => .succ (x.expand σ)
  | _, _, .cons a t, σ => .cons (a.expand σ) (t.expand σ)
  | _, _, .data k d, σ => .data k (d.expand σ)
  | _, _, .recur k d z s x, σ => .recur k (d.expand σ) (z.expand σ) (s.expand σ) (x.expand σ)
  | _, _, .pi a b, σ => .pi (a.expand σ) (b.expand (lift σ))
  | _, _, .lam a t, σ => .lam (a.expand σ) (t.expand (lift σ))
  | _, _, .app f x, σ => .app (f.expand σ) (x.expand σ)
  | _, _, .all a b, σ => .all (a.expand σ) (b.expand (lift σ))
  | _, _, .eq x y, σ => .eq (x.expand σ) (y.expand σ)
  | _, _, .nonempty a, σ => .nonempty (a.expand σ)
  | _, _, .quot d r, σ => .quot (d.expand σ) (r.expand σ)
  | _, _, .classOf d r x, σ => .classOf (d.expand σ) (r.expand σ) (x.expand σ)
  | _, _, .ren t r, σ => t.expand (σ ∘ r)
  | _, _, .inst t x, σ => t.expand (Fin.cases (x.expand σ) σ)

theorem correct (t : Raw n) (σ : Fin n → Exp m) (M : Model) (u : Env M n) (v : Env M m)
    (e : ∀ i, u i = (σ i).run M v) : t.emit.run M u = (t.expand σ).run M v := by
  have bind {l k : ℕ} {a : Env M l} {b : Env M k} {f : Fin l → Exp k}
      (h : ∀ i, a i = (f i).run M b) (x : M.A) :
      ∀ i, push x a i = (lift f i).run M (push x b) := by
    intro i
    cases i using Fin.cases
    · rfl
    exact h _
  induction t generalizing m with
  | var i => exact e i
  | prop | nil => rfl
  | succ x i => exact congrArg M.succ (i σ _ v e)
  | cons a t i j => exact congrArg₂ M.cons (i σ _ v e) (j σ _ v e)
  | data k d i => exact congrArg (M.data k) (i σ _ v e)
  | recur k d z s x i j l r =>
    exact congrArg₂ (fun f x => f x) (congrArg₂ (fun f x => f x)
      (congrArg₂ (M.recur k) (i σ _ v e) (j σ _ v e)) (l σ _ v e)) (r σ _ v e)
  | pi a b i j =>
    exact congrArg₂ M.pi (i σ _ v e) (funext fun x => j _ _ _ (bind e x))
  | lam a b i j =>
    exact congrArg₂ M.lam (i σ _ v e) (funext fun x => j _ _ _ (bind e x))
  | app f x i j => exact congrArg₂ M.app (i σ _ v e) (j σ _ v e)
  | all a b i j =>
    exact congrArg₂ (fun a p => M.proof (∀ x, M.e x a → M.e M.nil (p x))) (i σ _ v e)
      (funext fun x => j _ _ _ (bind e x))
  | eq x y i j =>
    exact congrArg₂ (fun x y => M.proof (x = y)) (i σ _ v e) (j σ _ v e)
  | nonempty a i => exact congrArg (fun a => M.proof (∃ x, M.e x a)) (i σ _ v e)
  | quot d r i j => exact congrArg₂ M.quot (i σ _ v e) (j σ _ v e)
  | classOf d r x i j l =>
    exact congrArg₂ (fun f x => f x) (congrArg₂ M.Class (i σ _ v e) (j σ _ v e)) (l σ _ v e)
  | ren t r i => exact i (σ ∘ r) _ v (fun x => e (r x))
  | inst t x i j =>
    apply i (Fin.cases (x.expand σ) σ) (push (x.emit.run M u) u) v
    intro a
    cases a using Fin.cases
    · exact j σ _ v e
    exact e _

theorem plug (t : Raw (n + 1)) (M : Model) (v : Env M n) (x : Exp n) :
    (t.emit.inst x).run M v = (t.expand (Fin.cases x Exp.var)).run M v := by
  apply t.correct _ _ (push (x.run M v) v)
  intro i
  cases i using Fin.cases <;> rfl

end Raw

end Hstar.Observation.Completion.Projection.CIC
