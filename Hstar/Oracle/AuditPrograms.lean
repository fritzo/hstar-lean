module

public import Hstar.Oracle.FiniteAlphabet

/-! # Computation used by the conversion rules in any combinatory algebra
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit
open Hstar.Algebra
open Hstar.Observation.Completion.Reflection.Finite (Alphabet unc bin)
open Hstar.Observation.Completion.Reflection.Formal (first second pointwise push)
open Hstar.Observation.Completion.Shallow (Splits)
open Hstar.Observation.Completion.DataTerms (cases shift curry dispatch dispatchBody)
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

theorem close (b : Expr (Fin 0)) : v(b.closeFin) = Algebra.eval Fin.elim0 b := by
  rw [Expr.closeFin, Algebra.denote_close, Algebra.eval_rename]
  congr 1
  funext i
  exact Fin.elim0 i

theorem bind {n : ℕ} (b : Expr (Fin (n + 1))) (e : Fin n → D) (x : D) :
    Algebra.eval e b.bindFin ⬝ x = Algebra.eval (Fin.cases x e) b := by
  rw [Expr.bindFin, Algebra.abstractOptimized_apply, Algebra.eval_rename]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem inj (x y z : D) : v(.inr) ⬝ x ⬝ y ⬝ z = z ⬝ x := by
  simp only [Term.inr,close,bind,Algebra.eval,Fin.cases_zero]
  rfl

theorem dispatch_at (x y z : D) : v(dispatch) ⬝ x ⬝ y ⬝ z = z ⬝ x ⬝ y := by
  simp only [dispatch,dispatchBody,close,bind,Algebra.eval]
  rfl

theorem step_at (k r f b p x : D) :
    v(Splits.stepTerm) ⬝ k ⬝ r ⬝ f ⬝ b ⬝ p ⬝ x =
      k ⬝ x ⬝ (f ⬝ p) ⬝ (v(.b) ⬝ (v(.c) ⬝ b ⬝ p) ⬝ (r ⬝ f ⬝ b ⬝ p)) := by
  simp only [Splits.stepTerm,Splits.body,close,bind,Algebra.eval]
  rfl

theorem unfold_fixed (f : D) :
    v(.leastFixedPoint) ⬝ f = f ⬝ (v(.leastFixedPoint) ⬝ f) := by
  have e : v(.leastFixedPoint) ⬝ f =
      v(.selfApply) ⬝ (v(.b) ⬝ f ⬝ v(.selfApply)) := by
    rw [Term.leastFixedPoint,Algebra.denote_close]
    exact Algebra.abstract_apply _ Empty.elim f
  have h (x : D) : v(.selfApply) ⬝ x = x ⬝ x := by
    change v(.w) ⬝ v(.identity) ⬝ x = _
    rw [Algebra.w_apply,Algebra.identity_apply]
  rw [e]
  conv_lhs => rw [h,Algebra.b_apply]

theorem act (f x : Term) : v(f ▹ x) = v(f) ⬝ v(x) := rfl

theorem compose (f g : Term) (x : D) : v(f ◆ g) ⬝ x = v(f) ⬝ (v(g) ⬝ x) :=
  Algebra.b_apply _ _ _

theorem shared (f g : Term) (x : D) :
    v(pointwise f g) ⬝ x = v(f) ⬝ x ⬝ (v(g) ⬝ x) := Algebra.s_apply _ _ _

theorem pushed (f g : Term) (x : D) :
    v(push f g) ⬝ x = v(.pair) ⬝ (v(f) ⬝ x) ⬝ (v(g) ⬝ x) := by
  rw [push,shared,compose]

theorem binary (f g t : Term) (x : D) :
    v(bin f g t) ⬝ x = v(f) ⬝ (v(g) ⬝ x) ⬝ (v(t) ⬝ x) := by
  rw [bin,shared,compose]

theorem fst_at (x y : D) : v(first) ⬝ (v(.pair) ⬝ x ⬝ y) = x := by
  rw [first,act,act,Algebra.c_apply,Algebra.identity_apply,Algebra.pair_apply,Algebra.k_apply]

theorem snd_at (x y : D) : v(second) ⬝ (v(.pair) ⬝ x ⬝ y) = y := by
  simp only [second,act,Algebra.c_apply,Algebra.identity_apply,Algebra.pair_apply,Algebra.k_apply]

theorem curry_at (f x y : D) : v(curry) ⬝ f ⬝ x ⬝ y = f ⬝ (v(.pair) ⬝ x ⬝ y) := by
  rw [curry,act,act,Algebra.c_apply,compose,Algebra.b_apply,Algebra.b_apply]

theorem unc_at (f x y : D) : v(unc) ⬝ f ⬝ x ⬝ y = f ⬝ (v(.pair) ⬝ y ⬝ x) := by
  rw [unc,compose,Algebra.c_apply,curry_at]

end Hstar.Observation.Completion.Reflection.Audit
