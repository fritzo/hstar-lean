module

public import Hstar.SystemF

/-!
# Substitution and conversion for the System F translation

Two independent de Bruijn scopes keep type substitution out of term
indices. Both substitutions commute with denotation, including inside
the inserted casts. Beta and eta then hold as contextual equalities
under the corresponding typing hypotheses.
-/

@[expose] public section

namespace Hstar.SystemF

open Observation (Behavior)
open Observation.Behavior (closure)
open TypeConstruction (IsClosure)

namespace Tm

def rename {n m p q : Nat} (types : Fin n → Fin p) (terms : Fin m → Fin q) : Tm n m → Tm p q
  | .var i => .var (terms i)
  | .lam a body => .lam (a.rename types) (body.rename types (liftRenaming terms))
  | .app f x => .app (f.rename types terms) (x.rename types terms)
  | .tlam body => .tlam (body.rename (liftRenaming types) terms)
  | .tapp f a => .tapp (f.rename types terms) (a.rename types)

/-- Substitute simultaneously for both sorts of free variables. -/
def subst {n m p q : Nat} (types : Fin n → Ty p) (terms : Fin m → Tm p q) : Tm n m → Tm p q
  | .var i => terms i
  | .lam a body => .lam (a.subst types)
    (body.subst types (Fin.cases (.var 0) (fun i => (terms i).rename id Fin.succ)))
  | .app f x => .app (f.subst types terms) (x.subst types terms)
  | .tlam body => .tlam (body.subst (Ty.liftSubst types) (fun i => (terms i).rename Fin.succ id))
  | .tapp f a => .tapp (f.subst types terms) (a.subst types)

def instantiateTerm {n m : Nat} (body : Tm n (m + 1)) (x : Tm n m) : Tm n m :=
  body.subst Ty.var (Fin.cases x Tm.var)

def instantiateType {n m : Nat} (body : Tm (n + 1) m) (a : Ty n) : Tm n m :=
  body.subst (Fin.cases a Ty.var) Tm.var

theorem denote_rename {n m p q : Nat} (t : Tm n m) (types : Fin n → Fin p) (terms : Fin m → Fin q)
    (ρ : Fin p → Behavior) (η : Fin q → Behavior) :
    (t.rename types terms).denote ρ η = t.denote (fun i => ρ (types i)) (fun i => η (terms i)) := by
  induction t generalizing p q with
  | var i => rfl
  | app f x ihf ihx => simp only [rename, denote_app, ihf, ihx]
  | tapp f a ih => simp only [rename, denote_tapp, ih, Ty.denote_rename]
  | lam a body ih =>
    apply Observation.Behavior.ext
    intro x
    rw [rename, denote_lam_apply, denote_lam_apply, ih, Ty.denote_rename]
    congr 1
    funext i
    exact Fin.cases rfl (fun j => by simp only [liftRenaming, Fin.cases_succ]) i
  | tlam body ih =>
    apply Observation.Behavior.ext
    intro x
    rw [rename, denote_tlam_apply, denote_tlam_apply, ih]
    congr 1
    funext i
    exact Fin.cases rfl (fun j => by simp only [liftRenaming, Fin.cases_succ]) i

theorem denote_subst {n m p q : Nat} (t : Tm n m)
    (types : Fin n → Ty p) (terms : Fin m → Tm p q) (ρ : Fin p → Behavior) (η : Fin q → Behavior) :
    (t.subst types terms).denote ρ η =
      t.denote (fun i => (types i).denote ρ) (fun i => (terms i).denote ρ η) := by
  induction t generalizing p q with
  | var i => rfl
  | app f x ihf ihx => simp only [subst, denote_app, ihf, ihx]
  | tapp f a ih => simp only [subst, denote_tapp, ih, Ty.denote_subst]
  | lam a body ih =>
    apply Observation.Behavior.ext
    intro x
    rw [subst, denote_lam_apply, denote_lam_apply, ih, Ty.denote_subst]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [Fin.cases_succ, denote_rename, id]
  | tlam body ih =>
    apply Observation.Behavior.ext
    intro x
    rw [subst, denote_tlam_apply, denote_tlam_apply, ih]
    congr 1
    · funext i
      refine Fin.cases rfl (fun j => ?_) i
      simp only [Ty.liftSubst, Fin.cases_succ, Ty.denote_rename]
    · simp only [denote_rename, Fin.cases_succ, id]

theorem denote_instantiateTerm {n m : Nat} (body : Tm n (m + 1)) (x : Tm n m)
    (ρ : Fin n → Behavior) (η : Fin m → Behavior) :
    (body.instantiateTerm x).denote ρ η = body.denote ρ (Fin.cases (x.denote ρ η) η) := by
  rw [instantiateTerm, denote_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem denote_instantiateType {n m : Nat} (body : Tm (n + 1) m) (a : Ty n)
    (ρ : Fin n → Behavior) (η : Fin m → Behavior) :
    (body.instantiateType a).denote ρ η = body.denote (Fin.cases (a.denote ρ) ρ) η := by
  rw [instantiateType, denote_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Term beta needs the supplied argument to inhabit the declared domain. -/
theorem denote_beta {n m : Nat} (a : Ty n) (body : Tm n (m + 1)) (x : Tm n m)
    (ρ : Fin n → Behavior) (η : Fin m → Behavior)
    (hx : Behavior.app (a.denote ρ) (x.denote ρ η) = x.denote ρ η) :
    (Tm.app (.lam a body) x).denote ρ η = (body.instantiateTerm x).denote ρ η := by
  rw [denote_app, denote_lam_apply, hx, denote_instantiateTerm]

/-- Type beta holds for arbitrary source type arguments in any closure
environment, including when the argument itself contains quantifiers. -/
theorem denote_typeBeta {n m : Nat} (body : Tm (n + 1) m) (a : Ty n)
    (ρ : Fin n → Behavior) (η : Fin m → Behavior) (hρ : ∀ i, IsClosure (ρ i)) :
    (Tm.tapp (.tlam body) a).denote ρ η = (body.instantiateType a).denote ρ η := by
  rw [denote_tapp, denote_tlam_apply, a.isClosure_denote ρ hρ, denote_instantiateType]

/-- Term eta holds when the function belongs to the translated arrow. -/
theorem denote_eta {n m : Nat} (a b : Ty n) (f : Tm n m)
    (ρ : Fin n → Behavior) (η : Fin m → Behavior) (ha : IsClosure (a.denote ρ))
    (hf : Behavior.app ((Ty.arr a b).denote ρ) (f.denote ρ η) = f.denote ρ η) :
    (Tm.lam a (.app (f.rename id Fin.succ) (.var 0))).denote ρ η = f.denote ρ η := by
  apply Observation.Behavior.ext
  intro x
  rw [denote_lam_apply, denote_app, denote_rename, denote_var, Fin.cases_zero]
  simp only [Fin.cases_succ, id]
  have atX := congrArg (fun g => Behavior.app g x) hf
  have atCast := congrArg (fun g => Behavior.app g (Behavior.app (a.denote ρ) x)) hf
  rw [Ty.denote_arr, TypeConstruction.arrow_apply] at atX
  rw [Ty.denote_arr, TypeConstruction.arrow_apply, ha.idempotent] at atCast
  exact atCast.symm.trans atX

/-- Type eta holds when the function belongs to the translated product. -/
theorem denote_typeEta {n m : Nat} (b : Ty (n + 1)) (f : Tm n m)
    (ρ : Fin n → Behavior) (η : Fin m → Behavior)
    (hf : Behavior.app (b.all.denote ρ) (f.denote ρ η) = f.denote ρ η) :
    (Tm.tlam (.tapp (f.rename Fin.succ id) (.var 0))).denote ρ η = f.denote ρ η := by
  apply Observation.Behavior.ext
  intro x
  rw [denote_tlam_apply, denote_tapp, denote_rename, Ty.denote_var, Fin.cases_zero]
  simp only [Fin.cases_succ, id]
  have atX := congrArg (fun g => Behavior.app g x) hf
  have atCast := congrArg (fun g => Behavior.app g (closure x)) hf
  rw [Ty.denote_all_apply] at atX
  rw [Ty.denote_all_apply, TypeConstruction.isClosure_closure x] at atCast
  exact atCast.symm.trans atX

end Tm
namespace Examples

def identityType : Ty 0 := .all (.arr (.var 0) (.var 0))

def identity : Tm 0 0 := .tlam (.lam (.var 0) (.var 0))

theorem identity_typed : HasType Fin.elim0 identity identityType :=
  .tlam (.lam (.var 0))

theorem identity_denote : (Algebra.denote identity.closedTerm : Behavior) = Algebra.denote .closure := by
  rw [Tm.denote_closedTerm]
  apply Observation.Behavior.ext
  intro a
  apply Observation.Behavior.ext
  intro x
  rw [identity, Tm.denote_tlam_apply, Tm.denote_lam_apply, Ty.denote_var, Fin.cases_zero,
    Tm.denote_var, Fin.cases_zero]
  rfl

/-- Instantiate the polymorphic identity at its own polymorphic type and
apply it to itself. The instantiation type has quantifiers under an arrow. -/
def identitySelfApplication : Tm 0 0 := .app (.tapp identity identityType) identity

theorem identitySelfApplication_typed : HasType Fin.elim0 identitySelfApplication identityType :=
  .app (.tapp identityType identity_typed) identity_typed

theorem identitySelfApplication_denote :
    (Algebra.denote identitySelfApplication.closedTerm : Behavior) = Algebra.denote identity.closedTerm := by
  rw [Tm.denote_closedTerm, Tm.denote_closedTerm, identitySelfApplication, Tm.denote_app,
    Tm.denote_tapp, identity, Tm.denote_tlam_apply, Tm.denote_lam_apply, Ty.denote_var,
    Fin.cases_zero, Tm.denote_var, Fin.cases_zero,
    identityType.isClosure_denote Fin.elim0 (fun i => Fin.elim0 i)]
  exact identity_typed.sound _ _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

end Examples
end Hstar.SystemF
