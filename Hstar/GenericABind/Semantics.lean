module

public import Hstar.GenericABind
import Hstar.Pair.Enumeration
public import Hstar.Constants
public import Mathlib.Tactic.ToAdditive

/-! Interpret the extended syntax with a supplied binder.
Live names are free variables in the compilation and receive an
environment of concrete behaviors. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

def abstractCore {α : Type} {n : Nat} (b : Hstar.Expr (α ⊕ Fin (n + 1))) : Hstar.Expr (α ⊕ Fin n) :=
  (b.rename (Sum.elim (fun a => some (.inl a)) (Fin.cases none (fun i => some (.inr i))))).abstract

def Expr.toCoreBy {α : Type} (live : Atom → α) (ctor : Hstar.Expr α) {n : Nat} :
    Expr n → Hstar.Expr (α ⊕ Fin n)
  | .var i => .var (.inr i)
  | .code c => .const c.erase
  | .atom a => .var (.inl (live a))
  | .app f x => .app (f.toCoreBy live ctor) (x.toCoreBy live ctor)
  | .join f x => .app (.app (.const .j) (f.toCoreBy live ctor)) (x.toCoreBy live ctor)
  | .lam b => abstractCore (b.toCoreBy live ctor)
  | .bind b => .app (ctor.rename Sum.inl) (abstractCore (abstractCore (b.toCoreBy live ctor)))

def Expr.choiceCore {n : Nat} (t : Expr n) :
    Hstar.Expr ((Atom ⊕ Unit) ⊕ Fin n) :=
  t.toCoreBy Sum.inl (.var (.inr ()))

def Expr.denoteWith {n : Nat} (ctor : Behavior) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) (t : Expr n) : Behavior :=
  Algebra.eval (Sum.elim (Sum.elim atoms (fun _ => ctor)) env) t.choiceCore

theorem abstractCore_apply {α : Type} {n : Nat} (atoms : α → Behavior) (env : Fin n → Behavior)
    (b : Hstar.Expr (α ⊕ Fin (n + 1))) (x : Behavior) :
    app (Algebra.eval (Sum.elim atoms env) (abstractCore b)) x =
      Algebra.eval (Sum.elim atoms (Fin.cases x env)) b := by
  change Algebra.app (Algebra.eval _ _) x = _
  rw [abstractCore, Algebra.abstract_apply, Algebra.eval_rename]
  congr 1
  funext i
  cases i with
  | inl a => rfl
  | inr j => exact Fin.cases rfl (fun _ => rfl) j

namespace Expr

variable {ctor : Behavior}

theorem denoteWith_var {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (i : Fin n) :
    (Expr.var i).denoteWith ctor atoms env = env i := rfl

theorem denoteWith_code {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (c : Observation.Code) :
    (Expr.code c).denoteWith ctor atoms env = ofCode c :=
  (Behavior.denote_eq _).trans (Behavior.sound c.erase_equiv)

theorem denoteWith_atom {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (a : Atom) :
    (Expr.atom a).denoteWith ctor atoms env = atoms a := rfl

theorem denoteWith_app {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (f x : Expr n) :
    (f.app x).denoteWith ctor atoms env = Observation.Behavior.app (f.denoteWith ctor atoms env) (x.denoteWith ctor atoms env) := rfl

theorem denoteWith_join {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (f x : Expr n) :
    (f.join x).denoteWith ctor atoms env = f.denoteWith ctor atoms env ⊔ x.denoteWith ctor atoms env :=
  Observation.Behavior.j_apply _ _

theorem denoteWith_lam_apply {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior)
    (b : Expr (n + 1)) (x : Behavior) :
    Observation.Behavior.app (b.lam.denoteWith ctor atoms env) x = b.denoteWith ctor atoms (Fin.cases x env) :=
  abstractCore_apply _ _ b.choiceCore x

theorem denoteWith_bind {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior)
    (b : Expr (n + 2)) :
    b.bind.denoteWith ctor atoms env =
      Observation.Behavior.app ctor ((b.lam.lam).denoteWith ctor atoms env) := rfl

theorem denoteWith_rename {n m : Nat} (t : Expr n) (ρ : Fin n → Fin m) (atoms : Atom → Behavior)
    (env : Fin m → Behavior) :
    (t.rename ρ).denoteWith ctor atoms env = t.denoteWith ctor atoms (fun i => env (ρ i)) := by
  induction t generalizing m with
  | var | code | atom => rfl
  | app _ _ hf hx => rw [rename, denoteWith_app, denoteWith_app, hf, hx]
  | join _ _ hf hx => rw [rename, denoteWith_join, denoteWith_join, hf, hx]
  | lam b ih =>
    apply Observation.Behavior.ext
    intro x
    rw [rename, denoteWith_lam_apply, denoteWith_lam_apply, ih]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | bind b ih =>
    rw [rename, denoteWith_bind, denoteWith_bind]
    congr 1
    apply Observation.Behavior.ext
    intro r
    apply Observation.Behavior.ext
    intro s
    rw [denoteWith_lam_apply, denoteWith_lam_apply, denoteWith_lam_apply, denoteWith_lam_apply, ih]
    congr 1
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.cases rfl (fun _ => rfl) i

theorem denoteWith_subst {n m : Nat} (t : Expr n) (σ : Fin n → Expr m)
    (atoms : Atom → Behavior) (env : Fin m → Behavior) :
    (t.subst σ).denoteWith ctor atoms env = t.denoteWith ctor atoms (fun i => (σ i).denoteWith ctor atoms env) := by
  induction t generalizing m with
  | var | code | atom => rfl
  | app _ _ hf hx => rw [subst, denoteWith_app, denoteWith_app, hf, hx]
  | join _ _ hf hx => rw [subst, denoteWith_join, denoteWith_join, hf, hx]
  | lam b ih =>
    apply Observation.Behavior.ext
    intro x
    rw [subst, denoteWith_lam_apply, denoteWith_lam_apply, ih]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact denoteWith_rename (σ j) Fin.succ atoms (Fin.cases x env)
  | bind b ih =>
    rw [subst, denoteWith_bind, denoteWith_bind]
    congr 1
    apply Observation.Behavior.ext
    intro r
    apply Observation.Behavior.ext
    intro s
    rw [denoteWith_lam_apply, denoteWith_lam_apply, denoteWith_lam_apply, denoteWith_lam_apply, ih]
    congr 1
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (((σ j).rename Fin.succ).rename Fin.succ).denoteWith ctor atoms
        (Fin.cases s (Fin.cases r env)) = _
      rw [denoteWith_rename, denoteWith_rename]
      rfl

theorem denoteWith_beta (b : Expr 1) (x : Expr 0) (atoms : Atom → Behavior) :
    (b.beta x).denoteWith ctor atoms Fin.elim0 =
      Observation.Behavior.app (b.lam.denoteWith ctor atoms Fin.elim0) (x.denoteWith ctor atoms Fin.elim0) := by
  rw [beta, denoteWith_subst, denoteWith_lam_apply]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

/-- The replay of a binder opening only needs inclusion of its chosen pair. -/
theorem denoteWith_openPair_le (b : Expr 2) (a : Nat) (atoms : Atom → Behavior)
    (hpair : Algebra.pair (atoms (.retract a)) (atoms (.sec a)) ≤ ctor) :
    (b.openPair a).denoteWith ctor atoms Fin.elim0 ≤ b.bind.denoteWith ctor atoms Fin.elim0 := by
  rw [openPair, denoteWith_subst, denoteWith_bind]
  have h := app_mono hpair (le_rfl : b.lam.lam.denoteWith ctor atoms Fin.elim0 ≤ _)
  rw [Behavior.pair_apply, denoteWith_lam_apply, denoteWith_lam_apply] at h
  apply h.trans'
  apply le_of_eq
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun k => Fin.elim0 k) j

end Expr
end Hstar.GenericABind
