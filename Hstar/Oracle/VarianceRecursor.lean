module

public import Hstar.Oracle.VarianceData
import Hstar.Oracle.AuditPrograms

/-! # List recursion retaining the tail for dependent elimination -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Variance
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "B" => Term.b
local notation "C" => Term.c
variable {s : Bundle} {x y f g h : Term}

open Formal (pointwise first second)
local notation "S" => Term.s
local notation "P" => Term.pair

def pair (x y : Term) := P ▹ x ▹ y
def evaluate (x : Term) := C ▹ I ▹ x
def prepend := B ◆ S ◆ (C ▹ I)

/-- Reconstruct the list in the first component and compute the motive in the second. -/
def step (op : Term) :=
  pointwise (S ◆ post P ◆ pre first ◆ prepend)
    ((C ▹ S ▹ second) ◆ pre first ◆ op)

def accumulator (z op t : Term) := t ▹ pair K z ▹ step op

def recursor (z op : Term) := second ◆ evaluate (step op) ◆ evaluate (pair K z)

open scoped Algebra
variable {A : Type} [CombinatoryAlgebra A]
local notation "V(" t ")" => (Algebra.denote t : A)

theorem apply_at (x : Term) (a : A) : V(evaluate x) ⬝ a = a ⬝ V(x) := by
  rw [evaluate,Audit.act,Audit.act,Algebra.c_apply,Algebra.identity_apply]

theorem prepend_at (a : Term) : (V(prepend) ⬝ V(a) : A) = V(cons a) := by
  rw [prepend,Audit.compose,Audit.compose]
  rfl

theorem step_at (op a t x : Term) :
    (V(step op) ⬝ V(a) ⬝ V(pair t x) : A) = V(pair (cons a ▹ t) (op ▹ a ▹ t ▹ x)) := by
  rw [step,Audit.shared,Audit.compose,Audit.compose,Audit.compose,Audit.compose,Audit.compose,
    prepend_at,Algebra.s_apply,post_at,pre_at,Audit.act (C ▹ S),Audit.act C S,
    Algebra.c_apply,Algebra.s_apply,pre_at,pair,Audit.act,Audit.act,Audit.fst_at,Audit.snd_at]
  rfl

variable (d : Direct.equations ⊆ s)
include d

theorem start (z op : Term) :
    Proves s (.eq (accumulator z op K) (pair K z)) := by
  apply Direct.basic d
  apply Delta.red.beta
  rw [accumulator,Audit.act,Audit.act K,Algebra.k_apply]

theorem advance {z op t x : Term} (a : Term)
    (i : Proves s (.eq (accumulator z op t) (pair t x))) :
    Proves s (.eq (accumulator z op (cons a ▹ t)) (pair (cons a ▹ t) (op ▹ a ▹ t ▹ x))) := by
  apply Proves.trans (y := step op ▹ a ▹ accumulator z op t)
  · apply Direct.basic d
    apply Delta.red.beta
    rw [accumulator,Audit.act,Audit.act (cons _ ▹ _),cons_at]
    rfl
  apply Proves.trans (.ap (.refl _) i)
  apply Direct.basic d
  apply Delta.red.beta
  exact step_at op a t x

theorem finish {z op t x : Term} (i : Proves s (.eq (accumulator z op t) (pair t x))) :
    Proves s (.eq (recursor z op ▹ t) x) := by
  apply Proves.trans (y := second ▹ accumulator z op t)
  · apply Direct.basic d
    apply Delta.red.beta
    rw [recursor,Audit.act,Audit.compose,Audit.compose,apply_at,apply_at]
    rfl
  apply Proves.trans (.ap (.refl _) i)
  apply Direct.basic d
  apply Delta.red.beta
  exact Audit.snd_at _ _

/-- The motive may depend on the whole input and may be proposition-valued.
Only the step requires a program realizing an operation on the fibers. -/
theorem eliminate_list {α : Type*} {M : List α → Sort*}
    (e : α → Term) (out : ∀ xs, M xs → Term) (base : M [])
    (next : ∀ a xs, M xs → M (a :: xs)) (op : Term)
    (acts : ∀ a xs v, Proves s (.eq (op ▹ e a ▹ list e xs ▹ out xs v)
      (out (a :: xs) (next a xs v)))) (xs : List α) :
    Proves s (.eq (recursor (out [] base) op ▹ list e xs)
      (out xs (List.rec (motive := M) base next xs))) := by
  apply finish d
  induction xs with
  | nil => exact start d _ _
  | cons a xs ih =>
    exact .trans (advance d (e a) ih) (.ap (.refl _) (acts a xs _))

end Hstar.Observation.Completion.Reflection.Work.Variance
