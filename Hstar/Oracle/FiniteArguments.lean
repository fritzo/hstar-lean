module

import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.AuditFresh

/-! # Sharing any finite number of arguments -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
open scoped Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "B" => Term.b
local notation "S" => Term.s
variable {A : Type} [CombinatoryAlgebra A] {m n l : ℕ}
local notation "V(" t ")" => (Algebra.denote t : A)

def feed (f : A) (xs : Fin n → A) := (List.ofFn xs).foldl (· ⬝ ·) f

theorem first (f : A) (xs : Fin (n + 1) → A) :
    feed f xs = feed (f ⬝ xs 0) (fun i : Fin n => xs i.succ) := by
  rw [feed,List.ofFn_succ,List.foldl_cons]
  rfl

theorem ext {f g : Audit.Open} (n : ℕ)
    (h : ∀ xs : Fin n → Audit.Open, feed f xs = feed g xs) : f = g := by
  induction n generalizing f g with
  | zero => exact h Fin.elim0
  | succ n ih =>
    apply Audit.open_base.ext
    intro x
    apply ih
    intro xs
    simpa only [first,Fin.cons_zero,Fin.cons_succ] using h (Fin.cons x xs)

def constant : ℕ → Term
  | 0 => I
  | n + 1 => K ◆ constant n

theorem constant_at (x : A) (xs : Fin n → A) :
    feed (V(constant n) ⬝ x) xs = x := by
  induction n with
  | zero => exact Algebra.identity_apply _
  | succ n ih =>
    rw [first,constant,Audit.compose,Algebra.k_apply,ih]

def project : (n : ℕ) → Fin n → Term
  | 0, j => j.elim0
  | n + 1, j => Fin.cases (constant n) (fun i => K ▹ project n i) j

theorem project_at (i : Fin n) (xs : Fin n → A) :
    feed V(project n i) xs = xs i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [first,project]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cases_zero,constant_at]
    rw [Fin.cases_succ,Audit.act,Algebra.k_apply,ih]

def distribute : ℕ → Term
  | 0 => I
  | n + 1 => S ◆ (B ▹ distribute n)

theorem distribute_at (f g : A) (xs : Fin n → A) :
    feed (V(distribute n) ⬝ f ⬝ g) xs = feed f xs ⬝ feed g xs := by
  induction n generalizing f g with
  | zero =>
    simp only [distribute,feed,List.ofFn_zero,List.foldl_nil,Algebra.identity_apply]
  | succ n ih =>
    rw [first,first f,first g,distribute,Audit.compose,
      Algebra.s_apply,Audit.act B,Algebra.b_apply,ih]

end Hstar.Observation.Completion.Reflection.Work.Action
