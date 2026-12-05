module

public import Hstar.SystemF.Types

/-!
# A cast-inserting translation for System F

Type abstraction takes an explicit closure argument. Term abstraction
casts the bound argument before any occurrence can use it. Both kinds of
application compile directly to application. The resulting finite terms
are checked in the concrete contextual observation quotient.
-/

@[expose] public section

namespace Hstar.SystemF

open Observation (Behavior)
open Observation.Behavior (closure)
open TypeConstruction (IsClosure)

namespace Tm

def compile {n m : Nat} {α : Type} (types : Fin n → Expr α) (terms : Fin m → Expr α) :
    Tm n m → Expr α
  | .var i => terms i
  | .lam a body =>
    (body.compile (weakenEnv types)
      (bindEnv terms (.app (a.compile (weakenEnv types)) (.var none)))).abstractOptimized
  | .app f x => .app (f.compile types terms) (x.compile types terms)
  | .tlam body =>
    (body.compile (bindEnv types (.app (.const .closure) (.var none)))
      (weakenEnv terms)).abstractOptimized
  | .tapp f a => .app (f.compile types terms) (a.compile types)

theorem eval_compile_congr {n m : Nat} (t : Tm n m) {α β : Type}
    (types : Fin n → Expr α) (types' : Fin n → Expr β)
    (terms : Fin m → Expr α) (terms' : Fin m → Expr β) (ρ : α → Behavior) (ρ' : β → Behavior)
    (hty : ∀ i, Algebra.eval ρ (types i) = Algebra.eval ρ' (types' i))
    (htm : ∀ i, Algebra.eval ρ (terms i) = Algebra.eval ρ' (terms' i)) :
    Algebra.eval ρ (t.compile types terms) = Algebra.eval ρ' (t.compile types' terms') := by
  induction t generalizing α β with
  | var i => exact htm i
  | app f x ihf ihx =>
    simp only [compile, Algebra.eval, ihf types types' terms terms' ρ ρ' hty htm,
      ihx types types' terms terms' ρ ρ' hty htm]
  | tapp f a ih =>
    simp only [compile, Algebra.eval, ih types types' terms terms' ρ ρ' hty htm,
      a.eval_compile_congr types types' ρ ρ' hty]
  | lam a body ih =>
    apply Observation.Behavior.ext
    intro x
    change Algebra.app (Algebra.eval ρ (_ : Expr (Option α)).abstractOptimized) x =
      Algebra.app (Algebra.eval ρ' (_ : Expr (Option β)).abstractOptimized) x
    rw [Algebra.abstractOptimized_apply, Algebra.abstractOptimized_apply]
    apply ih
    · intro i
      simpa only [eval_weakenEnv] using hty i
    · intro i
      rw [congrFun (eval_bindEnv _ _ _ _) i, congrFun (eval_bindEnv _ _ _ _) i]
      refine Fin.cases ?_ htm i
      simp only [Fin.cases_zero, Algebra.eval]
      rw [a.eval_compile_congr (weakenEnv types) (weakenEnv types') (Algebra.extend ρ x) (Algebra.extend ρ' x)
        (fun i => by
          simpa only [eval_weakenEnv] using hty i)]
      rfl
  | tlam body ih =>
    apply Observation.Behavior.ext
    intro x
    change Algebra.app (Algebra.eval ρ (_ : Expr (Option α)).abstractOptimized) x =
      Algebra.app (Algebra.eval ρ' (_ : Expr (Option β)).abstractOptimized) x
    rw [Algebra.abstractOptimized_apply, Algebra.abstractOptimized_apply]
    apply ih
    · intro i
      rw [congrFun (eval_bindEnv _ _ _ _) i, congrFun (eval_bindEnv _ _ _ _) i]
      exact Fin.cases rfl hty i
    · intro i
      simpa only [eval_weakenEnv] using htm i

def denote {n m : Nat} (t : Tm n m) (ρ : Fin n → Behavior) (η : Fin m → Behavior) : Behavior :=
  Algebra.eval (Sum.elim ρ η) (t.compile (fun i => .var (.inl i)) (fun i => .var (.inr i)))

theorem eval_compile {n m : Nat} (t : Tm n m) {α : Type}
    (types : Fin n → Expr α) (terms : Fin m → Expr α) (ρ : α → Behavior) :
    Algebra.eval ρ (t.compile types terms) =
      t.denote (fun i => Algebra.eval ρ (types i)) (fun i => Algebra.eval ρ (terms i)) :=
  t.eval_compile_congr types _ terms _ ρ _ (fun _ => rfl) (fun _ => rfl)

def closedTerm (t : Tm 0 0) : Term :=
  (t.compile (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).close

theorem denote_closedTerm (t : Tm 0 0) :
    (Algebra.denote t.closedTerm : Behavior) = t.denote Fin.elim0 Fin.elim0 := by
  rw [closedTerm, Algebra.denote_close, eval_compile]
  congr 1 <;> exact funext (fun i => Fin.elim0 i)

theorem denote_var {n m : Nat} (i : Fin m) (ρ : Fin n → Behavior) (η : Fin m → Behavior) :
    (Tm.var i).denote ρ η = η i := rfl

theorem denote_app {n m : Nat} (f x : Tm n m) (ρ : Fin n → Behavior) (η : Fin m → Behavior) :
    (Tm.app f x).denote ρ η = Behavior.app (f.denote ρ η) (x.denote ρ η) := rfl

theorem denote_lam_apply {n m : Nat} (a : Ty n) (body : Tm n (m + 1))
    (ρ : Fin n → Behavior) (η : Fin m → Behavior) (x : Behavior) :
    Behavior.app ((Tm.lam a body).denote ρ η) x = body.denote ρ (Fin.cases (Behavior.app (a.denote ρ) x) η) := by
  change Algebra.app (Algebra.eval (Sum.elim ρ η) (_ : Expr (Option (Fin n ⊕ Fin m))).abstractOptimized)
    x = _
  rw [Algebra.abstractOptimized_apply, eval_compile, eval_bindEnv]
  simp only [eval_weakenEnv, Algebra.eval, Sum.elim_inl, Sum.elim_inr, Ty.eval_compile, Algebra.extend]
  rfl

theorem denote_tlam_apply {n m : Nat} (body : Tm (n + 1) m)
    (ρ : Fin n → Behavior) (η : Fin m → Behavior) (x : Behavior) :
    Behavior.app ((Tm.tlam body).denote ρ η) x = body.denote (Fin.cases (closure x) ρ) η := by
  change Algebra.app (Algebra.eval (Sum.elim ρ η) (_ : Expr (Option (Fin n ⊕ Fin m))).abstractOptimized)
    x = _
  rw [Algebra.abstractOptimized_apply, eval_compile, eval_bindEnv]
  simp only [eval_weakenEnv, Algebra.eval, Sum.elim_inl, Sum.elim_inr, Algebra.extend]
  rfl

theorem denote_tapp {n m : Nat} (f : Tm n m) (a : Ty n)
    (ρ : Fin n → Behavior) (η : Fin m → Behavior) :
    (Tm.tapp f a).denote ρ η = Behavior.app (f.denote ρ η) (a.denote ρ) := by
  change Behavior.app (f.denote ρ η) (Algebra.eval (Sum.elim ρ η) (a.compile _)) = _
  rw [Ty.eval_compile]
  rfl

end Tm

/-- Each free term variable is fixed by its type cast. -/
def ModelsContext {n m : Nat} (Γ : Fin m → Ty n) (ρ : Fin n → Behavior) (η : Fin m → Behavior) : Prop :=
  ∀ i, Behavior.app ((Γ i).denote ρ) (η i) = η i

/-- Every well-typed System F term translates to a fixed point of its
type cast, in every closure-valued type environment and every term
environment satisfying its context. -/
theorem HasType.sound {n m : Nat} {Γ : Fin m → Ty n} {t : Tm n m} {a : Ty n}
    (ht : HasType Γ t a) (ρ : Fin n → Behavior) (η : Fin m → Behavior)
    (hρ : ∀ i, IsClosure (ρ i)) (hη : ModelsContext Γ ρ η) :
    Behavior.app (a.denote ρ) (t.denote ρ η) = t.denote ρ η := by
  induction ht with
  | var i => exact hη i
  | @lam n m Γ a b body hb ih =>
    apply Observation.Behavior.ext
    intro x
    rw [Ty.denote_arr, TypeConstruction.arrow_apply, Tm.denote_lam_apply,
      Tm.denote_lam_apply, (a.isClosure_denote ρ hρ).idempotent]
    apply ih ρ _ hρ
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (a.isClosure_denote ρ hρ).idempotent x
    · exact hη j
  | @app n m Γ a b f x hf hx ihf ihx =>
    rw [Tm.denote_app]
    have h := congrArg (fun g => Behavior.app g (x.denote ρ η)) (ihf ρ η hρ hη)
    rwa [Ty.denote_arr, TypeConstruction.arrow_apply, ihx ρ η hρ hη] at h
  | @tlam n m Γ b body hb ih =>
    apply Observation.Behavior.ext
    intro x
    rw [Ty.denote_all_apply, Tm.denote_tlam_apply, Tm.denote_tlam_apply,
      TypeConstruction.isClosure_closure x]
    apply ih (Fin.cases (closure x) ρ) η (fun i => Fin.cases (TypeConstruction.isClosure_closure x) hρ i)
    intro i
    simpa only [Ty.denote_rename, Fin.cases_succ] using hη i
  | @tapp n m Γ b f a hf ih =>
    rw [Tm.denote_tapp, Ty.denote_instantiate]
    have h := congrArg (fun g => Behavior.app g (a.denote ρ)) (ih ρ η hρ hη)
    rwa [Ty.denote_all_apply, a.isClosure_denote ρ hρ] at h

/-- The closed-program consequence for the actual finite compiled term. -/
theorem HasType.sound_closed {t : Tm 0 0} {a : Ty 0} (ht : HasType Fin.elim0 t a) :
    Behavior.app (a.denote Fin.elim0) (Algebra.denote t.closedTerm) = Algebra.denote t.closedTerm := by
  rw [Tm.denote_closedTerm]
  exact ht.sound _ _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

end Hstar.SystemF
