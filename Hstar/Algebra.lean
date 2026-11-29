module

public import Hstar.Combinators
public import Aesop.BuiltinRules
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Tactic.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Finiteness.Attr

/-!
# Algebraic proof interface

These structures state hypotheses for conditional algebraic results. No
instance representing H* is asserted here. In particular, extensionality,
join, and order compatibility must eventually be proved for the observational
semantics. S/K computation and bracket abstraction are sound in every instance.
-/

@[expose] public section

namespace Hstar

/-- An interpretation of the generators satisfying S/K computation. -/
class CombinatoryAlgebra (D : Type*) where
  app : D → D → D
  s : D
  k : D
  j : D
  app_s (f g x : D) : app (app (app s f) g) x = app (app f x) (app g x)
  app_k (x y : D) : app (app k x) y = x

namespace Algebra

variable {D : Type*} [CombinatoryAlgebra D]

abbrev app : D → D → D := CombinatoryAlgebra.app
scoped infixl:70 " ⬝ " => Hstar.Algebra.app

open CombinatoryAlgebra (app_s app_k)

/-- Interpret finite SKJ syntax. J's laws are supplied by `OrderedAlgebra`. -/
def denote : Term → D
  | .s => CombinatoryAlgebra.s
  | .k => CombinatoryAlgebra.k
  | .j => CombinatoryAlgebra.j
  | .app f x => denote f ⬝ denote x

theorem step_sound {t u : Term} (h : Step t u) :
    (denote t : D) = denote u := by
  induction h with
  | s => exact app_s _ _ _
  | k => exact app_k _ _
  | app_left _ _ ih => exact congrArg (fun f => f ⬝ _) ih
  | app_right _ _ ih => exact congrArg (fun x => _ ⬝ x) ih

theorem reduces_sound {t u : Term} (h : Reduces t u) :
    (denote t : D) = denote u := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (step_sound h)

@[simp] theorem s_apply (f g x : D) :
    denote .s ⬝ f ⬝ g ⬝ x = f ⬝ x ⬝ (g ⬝ x) := app_s f g x

@[simp] theorem k_apply (x y : D) : denote .k ⬝ x ⬝ y = x := app_k x y

@[simp] theorem identity_apply (x : D) : denote .identity ⬝ x = x := by
  change CombinatoryAlgebra.s ⬝ CombinatoryAlgebra.k ⬝ CombinatoryAlgebra.k ⬝ x = x
  exact (app_s _ _ _).trans (app_k _ _)

/-- Interpret an open expression in a semantic environment. -/
def eval {α : Type} (env : α → D) : Expr α → D
  | .var a => env a
  | .const t => denote t
  | .app f x => eval env f ⬝ eval env x

theorem eval_rename {α β : Type} (body : Expr α) (f : α → β) (env : β → D) :
    eval env (body.rename f) = eval (fun a => env (f a)) body := by
  induction body with
  | var => rfl
  | const => rfl
  | app _ _ ihf ihx => exact congrArg₂ app ihf ihx

def extend {α : Type} (env : α → D) (x : D) : Option α → D
  | none => x
  | some a => env a

theorem eval_substitute {α : Type} (body : Expr α) (env : α → Term) :
    (denote (body.eval env) : D) = eval (fun a => denote (env a)) body := by
  induction body with
  | var => rfl
  | const => rfl
  | app _ _ ihf ihx => exact congrArg₂ app ihf ihx

theorem denote_close (body : Expr Empty) :
    (denote body.close : D) = eval Empty.elim body := by
  rw [Expr.close, eval_substitute]
  congr 1
  funext a
  exact Empty.elim a

/-- Abstraction works at arbitrary semantic arguments, not only denotable ones. -/
theorem abstract_apply {α : Type} (body : Expr (Option α)) (env : α → D) (x : D) :
    eval env body.abstract ⬝ x = eval (extend env x) body := by
  induction body with
  | var a =>
    cases a with
    | none => exact identity_apply x
    | some a => exact app_k (env a) x
  | const t => exact app_k (denote t) x
  | app f g ihf ihg =>
    exact (app_s _ _ _).trans (congrArg₂ app ihf ihg)

theorem closed_abstract_apply (body : Expr (Option Empty)) (x : D) :
    denote body.abstract.close ⬝ x = eval (extend Empty.elim x) body :=
  (congrArg (fun f : D => f ⬝ x) (denote_close _)).trans
    (abstract_apply body Empty.elim x)

theorem closed_abstract_apply_two (body : Expr (Option (Option Empty))) (x y : D) :
    denote body.abstract.abstract.close ⬝ x ⬝ y =
      eval (extend (extend Empty.elim x) y) body :=
  (congrArg (fun f : D => f ⬝ y) (closed_abstract_apply body.abstract x)).trans
    (abstract_apply body (extend Empty.elim x) y)

@[simp] theorem b_apply (f g x : D) : denote .b ⬝ f ⬝ g ⬝ x = f ⬝ (g ⬝ x) := by
  simp only [Term.b, denote_close, abstract_apply, eval, extend]

@[simp] theorem c_apply (f x y : D) : denote .c ⬝ f ⬝ x ⬝ y = f ⬝ y ⬝ x := by
  simp only [Term.c, denote_close, abstract_apply, eval, extend]

@[simp] theorem w_apply (f x : D) : denote .w ⬝ f ⬝ x = f ⬝ x ⬝ x := by
  simp only [Term.w, denote_close, abstract_apply, eval, extend]

@[simp] theorem pair_apply (r t f : D) : denote .pair ⬝ r ⬝ t ⬝ f = f ⬝ r ⬝ t := by
  simp only [Term.pair, denote_close, abstract_apply, eval, extend]

def comp (f g : D) : D := denote .b ⬝ f ⬝ g
def pair (r t : D) : D := denote .pair ⬝ r ⬝ t

@[simp] theorem comp_apply (f g x : D) : comp f g ⬝ x = f ⬝ (g ⬝ x) := b_apply f g x

end Algebra

/-- The order laws to be justified by an observational model. -/
class OrderedAlgebra (D : Type*) [SemilatticeSup D] extends CombinatoryAlgebra D where
  app_mono {f g x y : D} : f ≤ g → x ≤ y → app f x ≤ app g y
  app_j (x y : D) : app (app j x) y = x ⊔ y
  sup_app (f g x : D) : app (f ⊔ g) x = app f x ⊔ app g x
  le_of_app_le {f g : D} : (∀ x, app f x ≤ app g x) → f ≤ g

namespace Algebra

variable {D : Type*} [SemilatticeSup D] [OrderedAlgebra D]

theorem app_mono {f g x y : D} (hfg : f ≤ g) (hxy : x ≤ y) : f ⬝ x ≤ g ⬝ y :=
  OrderedAlgebra.app_mono hfg hxy

theorem le_of_app_le {f g : D} (h : ∀ x, f ⬝ x ≤ g ⬝ x) : f ≤ g :=
  OrderedAlgebra.le_of_app_le h

theorem ext {f g : D} (h : ∀ x, f ⬝ x = g ⬝ x) : f = g :=
  (le_of_app_le (fun x => (h x).le)).antisymm
    (le_of_app_le (fun x => (h x).ge))

@[simp] theorem j_apply (x y : D) : denote .j ⬝ x ⬝ y = x ⊔ y :=
  OrderedAlgebra.app_j x y

theorem comp_assoc (f g h : D) : comp (comp f g) h = comp f (comp g h) := by
  apply ext
  intro x
  simp only [comp_apply]

@[simp] theorem comp_identity (f : D) : comp f (denote .identity) = f := by
  apply ext
  intro x
  simp only [comp_apply, identity_apply]

@[simp] theorem identity_comp (f : D) : comp (denote .identity) f = f := by
  apply ext
  intro x
  simp only [comp_apply, identity_apply]

theorem comp_mono {f g x y : D} (hfg : f ≤ g) (hxy : x ≤ y) : comp f x ≤ comp g y :=
  app_mono (app_mono le_rfl hfg) hxy

/-- The exact inequality used in the definition of A. -/
def Admissible (r t : D) : Prop := comp r t ≤ denote .identity

theorem admissible_iff (r t : D) : Admissible r t ↔ ∀ x, r ⬝ (t ⬝ x) ≤ x := by
  constructor
  · intro h x
    simpa only [comp_apply, identity_apply] using app_mono h (le_refl x)
  · intro h
    apply le_of_app_le
    simpa only [comp_apply, identity_apply] using h

end Algebra
end Hstar
