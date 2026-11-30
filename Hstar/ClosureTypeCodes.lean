module

public import Hstar.TypeClosure
public import Hstar.Polynomial.Types

/-!
# A finite syntax of closure-valued type constructions

The grammar has variables, certified atomic closures, hereditary arrows,
arbitrary finite Church polynomial bindings, and recursion within closures.
Every code compiles to finite S/K/J syntax with an exact denotation theorem.
The polynomial binder is the class proved in PolynomialTypes; arbitrary
mixed-variance codes under a new A binder are not assumed here.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior

/-- Atom indices refer to an externally supplied family of finite closures.
Index zero is the innermost recursive variable. -/
inductive Code : Nat → Type
  | var {n : Nat} : Fin n → Code n
  | atom {n : Nat} : Nat → Code n
  | arr {n : Nat} : Code n → Code n → Code n
  | polynomial {n : Nat} : List Nat → Code n
  | mu {n : Nat} : Code (n + 1) → Code n
  deriving Repr, DecidableEq

namespace Code

def compile (atoms : Nat → Term) : {n : Nat} → Code n → Expr (Fin n)
  | _, .var i => .var i
  | _, .atom i => .const (atoms i)
  | _, .arr a b => .app (.app (.const .typeArrow) (a.compile atoms)) (b.compile atoms)
  | _, .polynomial ns => .const (Polynomial.rawTerm (fun i : Fin ns.length => ns.get i))
  | _, .mu body => .app (.const .closureFixedPoint) (body.compile atoms).bindFin

def denote {n : Nat} (atoms : Nat → Term) (env : Fin n → Behavior) (code : Code n) : Behavior :=
  Algebra.eval env (code.compile atoms)

def closedTerm (atoms : Nat → Term) (code : Code 0) : Term := (code.compile atoms).closeFin

theorem denote_closedTerm (atoms : Nat → Term) (code : Code 0) :
    (Algebra.denote (code.closedTerm atoms) : Behavior) = code.denote atoms Fin.elim0 :=
  Expr.denote_closeFin _

theorem denote_arr {n : Nat} (atoms : Nat → Term) (env : Fin n → Behavior) (a b : Code n) :
    (Code.arr a b).denote atoms env = arrow (a.denote atoms env) (b.denote atoms env) := rfl

theorem denote_polynomial {n : Nat} (atoms : Nat → Term) (env : Fin n → Behavior) (ns : List Nat) :
    (Code.polynomial ns : Code n).denote atoms env =
      Polynomial.raw (fun i : Fin ns.length => ns.get i) := rfl

theorem denote_mu {n : Nat} (atoms : Nat → Term) (env : Fin n → Behavior) (body : Code (n + 1)) :
    body.mu.denote atoms env = closedFixedPoint (Algebra.eval env (body.compile atoms).bindFin) :=
  closureFixedPoint_apply _

theorem body_function_apply {n : Nat} (atoms : Nat → Term) (env : Fin n → Behavior)
    (body : Code (n + 1)) (x : Behavior) :
    app (Algebra.eval env (body.compile atoms).bindFin) x = body.denote atoms (Fin.cases x env) :=
  Expr.eval_bindFin_apply _ _ _

/-- All codes denote closures in every closure-valued environment. -/
theorem denotes_closure (atoms : Nat → Term)
    (ha : ∀ i, IsClosure (Algebra.denote (atoms i))) :
    ∀ {n : Nat} (code : Code n) (env : Fin n → Behavior),
      (∀ i, IsClosure (env i)) → IsClosure (code.denote atoms env) := by
  intro n code
  induction code with
  | var i => intro env he; exact he i
  | atom i => intro _ _; exact ha i
  | arr a b hia hib =>
    intro env he
    rw [denote_arr]
    exact (hia env he).arrow (hib env he)
  | polynomial ns =>
    intro env _
    rw [denote_polynomial]
    exact Polynomial.raw_closure _
  | mu body _ =>
    intro env _
    rw [denote_mu]
    exact isClosure_closedFixedPoint _

theorem closedTerm_isClosure (atoms : Nat → Term)
    (ha : ∀ i, IsClosure (Algebra.denote (atoms i))) (code : Code 0) :
    IsClosure (Algebra.denote (code.closedTerm atoms)) := by
  rw [denote_closedTerm]
  exact code.denotes_closure atoms ha Fin.elim0 (fun i => Fin.elim0 i)

/-- Closure-preservation of the body removes the V from recursive unfolding. -/
theorem denote_mu_unfold {n : Nat} (atoms : Nat → Term)
    (ha : ∀ i, IsClosure (Algebra.denote (atoms i))) (env : Fin n → Behavior)
    (he : ∀ i, IsClosure (env i)) (body : Code (n + 1)) :
    body.mu.denote atoms env = body.denote atoms (Fin.cases (body.mu.denote atoms env) env) := by
  rw [denote_mu]
  have hf : ∀ t, IsClosure t →
      IsClosure (app (Algebra.eval env (body.compile atoms).bindFin) t) := by
    intro t ht
    rw [body_function_apply]
    exact body.denotes_closure atoms ha _ (fun i => Fin.cases ht he i)
  have h := closedFixedPoint_unfold_of_preserves
    (Algebra.eval env (body.compile atoms).bindFin) hf
  rwa [body_function_apply] at h

theorem denote_mu_le {n : Nat} (atoms : Nat → Term) (env : Fin n → Behavior)
    (body : Code (n + 1)) {t : Behavior} (ht : IsClosure t)
    (hbody : body.denote atoms (Fin.cases t env) ≤ t) : body.mu.denote atoms env ≤ t := by
  rw [denote_mu]
  apply closedFixedPoint_le ht
  rwa [body_function_apply]

end Code
end Hstar.TypeConstruction
