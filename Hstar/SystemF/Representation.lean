module

public import Hstar.SystemF.Totality

/-! # Preservation of number-theoretic representation

The source criterion uses only syntactic beta conversion. The compiled
program has the same numerical graph in the observational quotient.
-/

@[expose] public noncomputable section

namespace Hstar.SystemF.Certificate

open Observation Observation.Behavior
open Hstar.PartrecCompiler (num)

inductive Converts : {n m : Nat} → Tm n m → Tm n m → Prop
  | refl {n m} (t : Tm n m) : Converts t t
  | symm {n m} {t u : Tm n m} : Converts t u → Converts u t
  | trans {n m} {t u v : Tm n m} : Converts t u → Converts u v → Converts t v
  | app {n m} {t u v w : Tm n m} : Converts t u → Converts v w → Converts (.app t v) (.app u w)
  | lam {n m} (a : Ty n) {t u : Tm n (m + 1)} : Converts t u → Converts (.lam a t) (.lam a u)
  | tapp {n m} {t u : Tm n m} (a : Ty n) : Converts t u → Converts (.tapp t a) (.tapp u a)
  | tlam {n m} {t u : Tm (n + 1) m} : Converts t u → Converts (.tlam t) (.tlam u)
  | term {n m} (a : Ty n) (t : Tm n (m + 1)) (x : Tm n m) :
      Converts (.app (.lam a t) x) (t.instantiateTerm x)
  | type {n m} (t : Tm (n + 1) m) (a : Ty n) :
      Converts (.tapp (.tlam t) a) (t.instantiateType a)

theorem Converts.sound {n m : Nat} {t u : Tm n m} (h : Converts t u) (e : Behavior) :
    eval t e = eval u e := by
  induction h generalizing e with
  | refl => rfl
  | symm _ ih => exact (ih e).symm
  | trans _ _ ht hu => exact (ht e).trans (hu e)
  | app _ _ ht hu => rw [eval_app, eval_app, ht, hu]
  | lam a _ ih =>
    apply Behavior.ext
    intro x
    rw [eval_lam, eval_lam, ih]
  | tapp _ _ ih => exact ih e
  | tlam _ ih => exact ih e
  | term => exact beta_term _ _ _ _
  | type => exact beta_type _ _ _

def body : Nat → Tm 1 2
  | 0 => .var 0
  | n + 1 => .app (.var 1) (body n)

def numeral (n : Nat) : Tm 0 0 := .tlam (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) (body n)))

theorem numeral_typed (n : Nat) : HasType Fin.elim0 (numeral n) natTy := by
  unfold numeral natTy
  apply HasType.tlam
  apply HasType.lam
  apply HasType.lam
  induction n with
  | zero => exact .var 0
  | succ n ih => exact .app (.var 1) ih

theorem eval_body (n : Nat) (e f x : Behavior) :
    eval (body n) (Algebra.pair x (Algebra.pair f e)) = run (church n) f x := by
  induction n with
  | zero =>
    rw [run_zero]
    exact head_pair _ _
  | succ n ih =>
    rw [body, eval_app, ih, run_succ]
    have h : eval (.var 1 : Tm 1 2) (Algebra.pair x (Algebra.pair f e)) = f := by
      change app (val (project (Fin.succ (0 : Fin 1)))) _ = f
      rw [project_succ, tail_pair]
      exact head_pair _ _
    rw [h]

theorem eval_numeral (n : Nat) (e : Behavior) : eval (numeral n) e = church n := by
  apply Behavior.ext
  intro f
  apply Behavior.ext
  intro x
  change app (app (eval (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) (body n))) e) f) x = _
  rw [eval_lam, eval_lam]
  exact eval_body _ _ _ _

def Represents (t : Tm 0 0) (f : Nat → Nat) : Prop :=
  HasType Fin.elim0 t (.arr natTy natTy) ∧
    ∀ n, Converts (.app t (numeral n)) (numeral (f n))

/-- The very same combinator that receives the certificate computes the
specified numerical function, without any normalization assumption in the compiler. -/
theorem Represents.compile {t : Tm 0 0} {f : Nat → Nat} (h : Represents t f) :
    Derives Fin.elim0 (val (erase t)) (.arr natTy natTy) ∧
      ∀ n, app (adapt (close (val (erase t)))) (num n) = num (f n) := by
  refine ⟨translate h.1, fun n => adapt_num ?_⟩
  have eq := (h.2 n).sound (Algebra.denote .identity)
  rw [eval_app, eval_numeral, eval_numeral] at eq
  exact eq

end Hstar.SystemF.Certificate
