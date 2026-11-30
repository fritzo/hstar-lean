module

public import Hstar.A.Applications

/-! Compile the extended syntax with A as the concrete binder.
Live names are free variables in the compilation and receive an
environment of concrete behaviors. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

def Expr.denote {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (t : Expr n) : Behavior :=
  t.denoteWith aConstructor atoms env

def Expr.evalClosed (atoms : Atom → Behavior) (t : Expr 0) : Behavior :=
  t.denote atoms Fin.elim0

namespace Expr

theorem denote_var {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (i : Fin n) :
    (Expr.var i).denote atoms env = env i :=
  @denoteWith_var aConstructor n atoms env i

theorem denote_code {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (c : Observation.Code) :
    (Expr.code c).denote atoms env = ofCode c :=
  @denoteWith_code aConstructor n atoms env c

theorem denote_atom {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (a : Atom) :
    (Expr.atom a).denote atoms env = atoms a :=
  @denoteWith_atom aConstructor n atoms env a

theorem denote_app {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (f x : Expr n) :
    (f.app x).denote atoms env = Observation.Behavior.app (f.denote atoms env) (x.denote atoms env) :=
  @denoteWith_app aConstructor n atoms env f x

theorem denote_join {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior) (f x : Expr n) :
    (f.join x).denote atoms env = f.denote atoms env ⊔ x.denote atoms env :=
  @denoteWith_join aConstructor n atoms env f x

theorem denote_lam_apply {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior)
    (b : Expr (n + 1)) (x : Behavior) :
    Observation.Behavior.app (b.lam.denote atoms env) x = b.denote atoms (Fin.cases x env) :=
  @denoteWith_lam_apply aConstructor n atoms env b x

theorem denote_bind {n : Nat} (atoms : Atom → Behavior) (env : Fin n → Behavior)
    (b : Expr (n + 2)) :
    b.bind.denote atoms env =
      Observation.Behavior.app aConstructor ((b.lam.lam).denote atoms env) :=
  @denoteWith_bind aConstructor n atoms env b

theorem denote_rename {n m : Nat} (t : Expr n) (ρ : Fin n → Fin m) (atoms : Atom → Behavior)
    (env : Fin m → Behavior) :
    (t.rename ρ).denote atoms env = t.denote atoms (fun i => env (ρ i)) :=
  @denoteWith_rename aConstructor n m t ρ atoms env

theorem denote_subst {n m : Nat} (t : Expr n) (σ : Fin n → Expr m)
    (atoms : Atom → Behavior) (env : Fin m → Behavior) :
    (t.subst σ).denote atoms env = t.denote atoms (fun i => (σ i).denote atoms env) :=
  @denoteWith_subst aConstructor n m t σ atoms env

theorem denote_beta (b : Expr 1) (x : Expr 0) (atoms : Atom → Behavior) :
    (b.beta x).denote atoms Fin.elim0 =
      Observation.Behavior.app (b.lam.denote atoms Fin.elim0) (x.denote atoms Fin.elim0) :=
  @denoteWith_beta aConstructor b x atoms
theorem denote_openPair_le (b : Expr 2) (a : Nat) (atoms : Atom → Behavior)
    (hadm : Algebra.Admissible (atoms (.retract a)) (atoms (.sec a))) :
    (b.openPair a).denote atoms Fin.elim0 ≤ b.bind.denote atoms Fin.elim0 :=
  denoteWith_openPair_le b a atoms (pair_le_aConstructor hadm)

theorem denoteWith_aConstructor {n : Nat} (t : Expr n) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) : t.denoteWith aConstructor atoms env = t.denote atoms env := rfl

end Expr
end Hstar.GenericABind
