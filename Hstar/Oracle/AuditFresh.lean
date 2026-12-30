module

public import Hstar.Oracle.AuditEquations
import Hstar.Oracle.AuditPrograms

/-! # Finite equality proofs with fresh probes

An open expression is a finite application tree with numbered variables
and finite program constants. Extensionality takes one premise on a
fresh variable, with freshness checked by a numerical bound.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
local infixl:70 " ⋆ " => Expr.app
local notation "E" => Expr ℕ
local notation "s0" => Expr.const Term.s
local notation "k0" => Expr.const Term.k
local notation "t0" => Expr.const Term.top
local notation "b0" => Expr.const Term.bottom

def limit : E → ℕ
  | .var i => i + 1
  | .const _ => 0
  | .app f x => max (limit f) (limit x)

inductive Equal : E → E → Prop where
  | refl (x) : Equal x x
  | symm {x y} : Equal x y → Equal y x
  | trans {x y z} : Equal x y → Equal y z → Equal x z
  | ap {f g x y} : Equal f g → Equal x y → Equal (f ⋆ x) (g ⋆ y)
  | expand (f x) : Equal (.const (.app f x)) (.const f ⋆ .const x)
  | subst (f g x) : Equal (s0 ⋆ f ⋆ g ⋆ x) ((f ⋆ x) ⋆ (g ⋆ x))
  | const (x y) : Equal (k0 ⋆ x ⋆ y) x
  | top (x) : Equal (t0 ⋆ x) t0
  | bottom (x) : Equal (b0 ⋆ x) b0
  | probe {x y i} : limit x ≤ i → limit y ≤ i →
      Equal (x ⋆ .var i) (y ⋆ .var i) → Equal x y

variable {D : Type*} [CombinatoryAlgebra D]

theorem ignore (e : ℕ → D) (z : D) {i : ℕ} {x : E} (h : limit x ≤ i) :
    Algebra.eval (Function.update e i z) x = Algebra.eval e x := by
  induction x with
  | const => rfl
  | var j =>
    have n : j ≠ i := Nat.ne_of_lt h
    exact Function.update_of_ne n _ _
  | app f x l r =>
    rw [limit,max_le_iff] at h
    exact congrArg₂ Algebra.app (l h.1) (r h.2)

theorem Equal.sound (b : Base D)
    (t : ∀ z : D, Algebra.denote .top ⬝ z = Algebra.denote .top)
    {x y} (d : Equal x y) (e : ℕ → D) : Algebra.eval e x = Algebra.eval e y := by
  induction d generalizing e with
  | refl => rfl
  | symm _ i => exact (i e).symm
  | trans _ _ i j => exact (i e).trans (j e)
  | ap _ _ i j => exact congrArg₂ Algebra.app (i e) (j e)
  | expand => rfl
  | subst => exact Algebra.s_apply _ _ _
  | const => exact Algebra.k_apply _ _
  | top => exact t _
  | bottom => exact b.bot _
  | @probe x y i l r _ ih =>
    apply b.ext
    intro z
    have m := ih (Function.update e i z)
    change Algebra.eval _ x ⬝ Function.update e i z i =
      Algebra.eval _ y ⬝ Function.update e i z i at m
    rwa [ignore e z l,ignore e z r,Function.update_self] at m

def relation : Setoid E := ⟨Equal,Equal.refl,fun h => h.symm,fun h i => h.trans i⟩
def Open := Quotient relation
def cls (x : E) : Open := Quotient.mk relation x

theorem cls_eq (x y : E) : cls x = cls y ↔ Equal x y :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ relation x y h⟩

def applyOpen (x y : Open) : Open :=
  Quotient.liftOn₂ (s₁ := relation) (s₂ := relation) x y (fun f a => cls (f ⋆ a))
    (fun _ _ _ _ h k => (cls_eq _ _).mpr (Equal.ap h k))

instance : CombinatoryAlgebra Open where
  app := applyOpen
  s := cls s0
  k := cls k0
  j := cls (.const .j)
  app_s f g x := by
    obtain ⟨f,rfl⟩ := Quotient.exists_rep (s := relation) f
    obtain ⟨g,rfl⟩ := Quotient.exists_rep (s := relation) g
    obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := relation) x
    exact (cls_eq _ _).mpr (.subst f g x)
  app_k x y := by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := relation) x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep (s := relation) y
    exact (cls_eq _ _).mpr (.const x y)

theorem repr_term (t : Term) : (Algebra.denote t : Open) = cls (.const t) := by
  induction t with
  | s | k | j => rfl
  | app f x i j =>
    rw [act,i,j]
    exact (cls_eq _ _).mpr (Equal.expand f x).symm

theorem open_base : Base Open where
  ext := by
    intro x y h
    obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := relation) x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep (s := relation) y
    let i := max (limit x) (limit y)
    exact (cls_eq _ _).mpr (.probe (le_max_left _ _) (le_max_right _ _)
      ((cls_eq _ _).mp (h (cls (.var i)))))
  bot x := by
    rw [repr_term]
    obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := relation) x
    exact (cls_eq _ _).mpr (.bottom x)

theorem open_top (x : Open) : Algebra.denote .top ⬝ x = Algebra.denote .top := by
  rw [repr_term]
  obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := relation) x
  exact (cls_eq _ _).mpr (.top x)

end Hstar.Observation.Completion.Reflection.Audit
