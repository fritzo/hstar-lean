module

public import Hstar.GenericABind
public import Hstar.AApplications
import Hstar.AReduction

/-! Compile the extended syntax with A as the concrete binder.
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

def Expr.toCore {n : Nat} (t : Expr n) : Hstar.Expr (Atom ⊕ Fin n) :=
  t.toCoreBy id (.const .aConstructor)

def Expr.denote {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (t : Expr n) : Behavior :=
  Algebra.eval (Sum.elim atoms env) t.toCore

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

theorem denote_var {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (i : Fin n) :
    (Expr.var i).denote atoms env = env i := rfl

theorem denote_code {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (c : Observation.Code) :
    (Expr.code c).denote atoms env = ofCode c :=
  (Behavior.denote_eq _).trans (Behavior.sound c.erase_equiv)

theorem denote_atom {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (a : Atom) :
    (Expr.atom a).denote atoms env = atoms a := rfl

theorem denote_app {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (f x : Expr n) :
    (f.app x).denote atoms env = Observation.Behavior.app (f.denote atoms env) (x.denote atoms env) := rfl

theorem denote_join {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (f x : Expr n) :
    (f.join x).denote atoms env = f.denote atoms env ⊔ x.denote atoms env :=
  Observation.Behavior.j_apply _ _

theorem denote_lam_apply {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior)
    (b : Expr (n + 1)) (x : Behavior) :
    Observation.Behavior.app (b.lam.denote atoms env) x = b.denote atoms (Fin.cases x env) :=
  abstractCore_apply atoms env b.toCore x

theorem denote_bind {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior)
    (b : Expr (n + 2)) :
    b.bind.denote atoms env =
      Observation.Behavior.app aConstructor ((b.lam.lam).denote atoms env) := rfl

theorem denote_rename {n m : Nat} (t : Expr n) (ρ : Fin n → Fin m) (atoms : Atom → Behavior)
    (env : Fin m → Behavior) :
    (t.rename ρ).denote atoms env = t.denote atoms (fun i => env (ρ i)) := by
  induction t generalizing m with
  | var | code | atom => rfl
  | app _ _ hf hx => rw [rename, denote_app, denote_app, hf, hx]
  | join _ _ hf hx => rw [rename, denote_join, denote_join, hf, hx]
  | lam b ih =>
    apply Observation.Behavior.ext
    intro x
    rw [rename, denote_lam_apply, denote_lam_apply, ih]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | bind b ih =>
    rw [rename, denote_bind, denote_bind]
    congr 1
    apply Observation.Behavior.ext
    intro r
    apply Observation.Behavior.ext
    intro s
    rw [denote_lam_apply, denote_lam_apply, denote_lam_apply, denote_lam_apply, ih]
    congr 1
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.cases rfl (fun _ => rfl) i

theorem denote_subst {n m : Nat} (t : Expr n) (σ : Fin n → Expr m)
    (atoms : Atom → Behavior) (env : Fin m → Behavior) :
    (t.subst σ).denote atoms env = t.denote atoms (fun i => (σ i).denote atoms env) := by
  induction t generalizing m with
  | var | code | atom => rfl
  | app _ _ hf hx => rw [subst, denote_app, denote_app, hf, hx]
  | join _ _ hf hx => rw [subst, denote_join, denote_join, hf, hx]
  | lam b ih =>
    apply Observation.Behavior.ext
    intro x
    rw [subst, denote_lam_apply, denote_lam_apply, ih]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact denote_rename (σ j) Fin.succ atoms (Fin.cases x env)
  | bind b ih =>
    rw [subst, denote_bind, denote_bind]
    congr 1
    apply Observation.Behavior.ext
    intro r
    apply Observation.Behavior.ext
    intro s
    rw [denote_lam_apply, denote_lam_apply, denote_lam_apply, denote_lam_apply, ih]
    congr 1
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (((σ j).rename Fin.succ).rename Fin.succ).denote atoms
        (Fin.cases s (Fin.cases r env)) = _
      rw [denote_rename, denote_rename]
      rfl

theorem denote_beta (b : Expr 1) (x : Expr 0) (atoms : Atom → Behavior) :
    (b.beta x).denote atoms Fin.elim0 =
      Observation.Behavior.app (b.lam.denote atoms Fin.elim0) (x.denote atoms Fin.elim0) := by
  rw [beta, denote_subst, denote_lam_apply]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem denote_openPair_le (b : Expr 2) (a : Nat) (atoms : Atom → Behavior)
    (hadm : Algebra.Admissible (atoms (.retract a)) (atoms (.sec a))) :
    (b.openPair a).denote atoms Fin.elim0 ≤ b.bind.denote atoms Fin.elim0 := by
  rw [openPair, denote_subst, denote_bind]
  have h := aBind_instance_le (b.lam.lam.denote atoms Fin.elim0) [] hadm
  rw [applyList, applyList, denote_lam_apply, denote_lam_apply] at h
  apply h.trans'
  apply le_of_eq
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun k => Fin.elim0 k) j

end Expr
end Hstar.GenericABind
