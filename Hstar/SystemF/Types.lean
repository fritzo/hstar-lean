module

public import Hstar.SystemF.Syntax
public import Hstar.DependentTypeClosure

/-!
# Closure types for System F

The quantifier passes a closure as an ordinary runtime argument. It is
the dependent arrow over V, the least-closure operator. Earlier type
variables remain in scope beneath the quantifier.
-/

@[expose] public section

namespace Hstar.SystemF

open Observation (Behavior)
open Observation.Behavior (app closure)
open TypeConstruction (IsClosure)

/-- Extend a compiler environment under an abstraction. -/
def weakenEnv {ι α : Type} (env : ι → Expr α) : ι → Expr (Option α) :=
  fun i => (env i).rename some

/-- Bind the newest variable to an expression in the extended scope. -/
def bindEnv {n : Nat} {α : Type} (env : Fin n → Expr α) (x : Expr (Option α)) :
    Fin (n + 1) → Expr (Option α) :=
  Fin.cases x (weakenEnv env)

theorem eval_weakenEnv {ι α : Type} (env : ι → Expr α) (ρ : α → Behavior)
    (x : Behavior) (i : ι) :
    Algebra.eval (Algebra.extend ρ x) (weakenEnv env i) = Algebra.eval ρ (env i) :=
  Algebra.eval_rename _ _ _

theorem eval_bindEnv {n : Nat} {α : Type} (env : Fin n → Expr α) (ρ : α → Behavior)
    (x : Behavior) (e : Expr (Option α)) :
    (fun i => Algebra.eval (Algebra.extend ρ x) (bindEnv env e i)) =
      Fin.cases (Algebra.eval (Algebra.extend ρ x) e) (fun i => Algebra.eval ρ (env i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simpa only [bindEnv, Fin.cases_succ] using eval_weakenEnv env ρ x j

namespace Ty

def compile {n : Nat} {α : Type} (env : Fin n → Expr α) : Ty n → Expr α
  | .var i => env i
  | .arr a b => .app (.app (.const .typeArrow) (a.compile env)) (b.compile env)
  | .all b =>
    .app (.app (.const .dependentArrow) (.const .closure))
      (b.compile (bindEnv env (.var none))).abstractOptimized

theorem eval_compile_congr {n : Nat} (t : Ty n) {α β : Type}
    (env : Fin n → Expr α) (env' : Fin n → Expr β) (ρ : α → Behavior) (ρ' : β → Behavior)
    (h : ∀ i, Algebra.eval ρ (env i) = Algebra.eval ρ' (env' i)) :
    Algebra.eval ρ (t.compile env) = Algebra.eval ρ' (t.compile env') := by
  induction t generalizing α β with
  | var i => exact h i
  | arr a b iha ihb =>
    simp only [compile, Algebra.eval, iha env env' ρ ρ' h, ihb env env' ρ ρ' h]
  | all b ih =>
    suffices hf : Algebra.eval ρ (b.compile (bindEnv env (.var none))).abstractOptimized =
        Algebra.eval ρ' (b.compile (bindEnv env' (.var none))).abstractOptimized by
      simp only [compile, Algebra.eval, hf]
    apply Observation.Behavior.ext
    intro x
    change Algebra.app _ x = Algebra.app _ x
    rw [Algebra.abstractOptimized_apply, Algebra.abstractOptimized_apply]
    apply ih
    intro i
    rw [congrFun (eval_bindEnv env ρ x (.var none)) i,
      congrFun (eval_bindEnv env' ρ' x (.var none)) i]
    exact Fin.cases rfl h i

def denote {n : Nat} (t : Ty n) (ρ : Fin n → Behavior) : Behavior :=
  Algebra.eval ρ (t.compile Expr.var)

theorem eval_compile {n : Nat} (t : Ty n) {α : Type}
    (env : Fin n → Expr α) (ρ : α → Behavior) :
    Algebra.eval ρ (t.compile env) = t.denote (fun i => Algebra.eval ρ (env i)) :=
  t.eval_compile_congr env Expr.var ρ _ (fun _ => rfl)

theorem denote_var {n : Nat} (i : Fin n) (ρ : Fin n → Behavior) :
    (Ty.var i).denote ρ = ρ i := rfl

theorem denote_arr {n : Nat} (a b : Ty n) (ρ : Fin n → Behavior) :
    (Ty.arr a b).denote ρ = TypeConstruction.arrow (a.denote ρ) (b.denote ρ) := rfl

theorem denote_all_apply {n : Nat} (b : Ty (n + 1)) (ρ : Fin n → Behavior) (f x : Behavior) :
    app (app (b.all.denote ρ) f) x =
      app (b.denote (Fin.cases (closure x) ρ)) (app f (closure x)) := by
  change app (app (TypeConstruction.dependentArrow (Algebra.denote .closure)
    (Algebra.eval ρ (b.compile (bindEnv Expr.var (.var none))).abstractOptimized)) f) x = _
  rw [TypeConstruction.dependentArrow_apply]
  congr 1
  change Algebra.app (Algebra.eval ρ (b.compile (bindEnv Expr.var (.var none))).abstractOptimized)
    (closure x) = _
  rw [Algebra.abstractOptimized_apply, eval_compile, eval_bindEnv]
  rfl

theorem denote_rename {n p : Nat} (t : Ty n) (σ : Fin n → Fin p) (ρ : Fin p → Behavior) :
    (t.rename σ).denote ρ = t.denote (fun i => ρ (σ i)) := by
  induction t generalizing p with
  | var i => rfl
  | arr a b iha ihb => simp only [rename, denote_arr, iha, ihb]
  | all b ih =>
    apply Observation.Behavior.ext
    intro f
    apply Observation.Behavior.ext
    intro x
    rw [rename, denote_all_apply, denote_all_apply, ih]
    congr 2
    funext i
    exact Fin.cases rfl (fun j => by simp only [liftRenaming, Fin.cases_succ]) i

theorem denote_subst {n p : Nat} (t : Ty n) (σ : Fin n → Ty p) (ρ : Fin p → Behavior) :
    (t.subst σ).denote ρ = t.denote (fun i => (σ i).denote ρ) := by
  induction t generalizing p with
  | var i => rfl
  | arr a b iha ihb => simp only [subst, denote_arr, iha, ihb]
  | all b ih =>
    apply Observation.Behavior.ext
    intro f
    apply Observation.Behavior.ext
    intro x
    rw [subst, denote_all_apply, denote_all_apply, ih]
    congr 2
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [liftSubst, Fin.cases_succ, denote_rename]

theorem denote_instantiate {n : Nat} (b : Ty (n + 1)) (a : Ty n) (ρ : Fin n → Behavior) :
    (b.instantiate a).denote ρ = b.denote (Fin.cases (a.denote ρ) ρ) := by
  rw [instantiate, denote_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Every System F type, including a quantifier inside an arrow, denotes a
closure when its free type variables denote closures. -/
theorem isClosure_denote {n : Nat} (t : Ty n) (ρ : Fin n → Behavior)
    (hρ : ∀ i, IsClosure (ρ i)) : IsClosure (t.denote ρ) := by
  induction t with
  | var i => exact hρ i
  | arr a b iha ihb => exact (iha ρ hρ).arrow (ihb ρ hρ)
  | all b ih =>
    change IsClosure (TypeConstruction.dependentArrow (Algebra.denote .closure)
      (Algebra.eval ρ (b.compile (bindEnv Expr.var (.var none))).abstractOptimized))
    apply TypeConstruction.isClosure_forall_closures
    intro a ha
    change IsClosure (Algebra.app _ a)
    rw [Algebra.abstractOptimized_apply, eval_compile, eval_bindEnv]
    exact ih (Fin.cases a ρ) (fun i => Fin.cases ha hρ i)

end Ty
end Hstar.SystemF
