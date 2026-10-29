module

public import Hstar.Reduction

/-!
# Verified bracket abstraction

Open expressions contain variables, finite closed SKJ terms, and application.
`Option α` extends a variable context by one variable: `none` is the new bound
variable and `some a` is an older variable. Repeating `Option` gives scoped
de Bruijn variables without arithmetic on indices.

Abstraction uses only I, K, and S. Its correctness is a reduction theorem,
independent of observational equality, extensionality, and join laws.
-/

@[expose] public section

namespace Hstar

/-- Open combinatory expressions whose variables range over `α`. -/
inductive Expr (α : Type) where
  | var : α → Expr α
  | const : Term → Expr α
  | app : Expr α → Expr α → Expr α
  deriving DecidableEq, Repr

namespace Expr

/-- Rename free variables without changing application structure. -/
def rename {α β : Type} (f : α → β) : Expr α → Expr β
  | .var a => .var (f a)
  | .const t => .const t
  | .app g x => .app (rename f g) (rename f x)

/-- Substitute closed SKJ terms for all free variables. -/
def eval {α : Type} (env : α → Term) : Expr α → Term
  | .var a => env a
  | .const t => t
  | .app f x => .app (eval env f) (eval env x)

/-- Extend an environment by the value of the newest variable. -/
def extend {α : Type} (env : α → Term) (x : Term) : Option α → Term
  | none => x
  | some a => env a

/-- Eliminate the newest variable using the standard bracket abstraction. -/
def abstract {α : Type} : Expr (Option α) → Expr α
  | .var none => .const .identity
  | .var (some a) => .app (.const .k) (.var a)
  | .const t => .app (.const .k) (.const t)
  | .app f x => .app (.app (.const .s) (abstract f)) (abstract x)

/-- Applying the compiled abstraction computes substitution. -/
theorem abstract_apply {α : Type} (body : Expr (Option α))
    (env : α → Term) (x : Term) :
    Reduces (.app (eval env body.abstract) x) (eval (extend env x) body) := by
  induction body with
  | var a =>
    cases a with
    | none => exact identity_apply x
    | some a => exact .single (.k (env a) x)
  | const t => exact .single (.k t x)
  | app f g ihf ihg =>
    exact .tail (.s (eval env f.abstract) (eval env g.abstract) x) (ihf.app ihg)

/-- Compile a variable-free expression to the original finite SKJ syntax. -/
def close (body : Expr Empty) : Term := eval Empty.elim body

/-- Apply two nested abstractions to two closed arguments. -/
theorem abstract_apply_two
    (body : Expr (Option (Option Empty))) (x y : Term) :
    Reduces (.app (.app (close body.abstract.abstract) x) y)
      (body.eval (extend (extend Empty.elim x) y)) :=
  ((abstract_apply body.abstract Empty.elim x).app_left y).trans
    (abstract_apply body (extend Empty.elim x) y)

/-- Apply three nested abstractions to three closed arguments. -/
theorem abstract_apply_three
    (body : Expr (Option (Option (Option Empty)))) (x y z : Term) :
    Reduces (.app (.app (.app (close body.abstract.abstract.abstract) x) y) z)
      (body.eval (extend (extend (extend Empty.elim x) y) z)) :=
  ((abstract_apply_two body.abstract x y).app_left z).trans
    (abstract_apply body (extend (extend Empty.elim x) y) z)

end Expr
end Hstar
