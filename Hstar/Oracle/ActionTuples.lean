module

public import Hstar.Oracle.ArgumentSubstitution
import Hstar.Oracle.AuditPrograms

/-! # Finite tuples as functions on curried consumers -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
open scoped Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "C" => Term.c
variable {A : Type} [CombinatoryAlgebra A] {m n l : ℕ}
local notation "V(" t ")" => (Algebra.denote t : A)

def push (xs : List Term) (t : Term) :=
  xs.foldl (fun v x => (C ▹ I ▹ x) ◆ v) t

theorem push_at (xs : List Term) (t : Term) (k : A) :
    V(push xs t) ⬝ k = xs.foldl (fun v x => v ⬝ V(x)) (V(t) ⬝ k) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    change V(push xs ((C ▹ I ▹ a) ◆ t)) ⬝ k = _
    rw [ih,Audit.compose,Audit.act (C ▹ I),Audit.act C,Algebra.c_apply,
      Algebra.identity_apply,List.foldl_cons]

def tuple (xs : Fin n → Term) := push (List.ofFn xs) I

theorem tuple_at (xs : Fin n → Term) (k : A) :
    V(tuple xs) ⬝ k = feed k (fun i => V(xs i)) := by
  rw [tuple,push_at,Algebra.identity_apply,feed]
  change _ = (List.ofFn ((Algebra.denote : Term → A) ∘ xs)).foldl _ _
  rw [← List.map_ofFn,List.foldl_map]

def read (i : Fin n) := C ▹ I ▹ project n i

theorem read_at (i : Fin n) (xs : Fin n → Term) :
    (V(read i) ⬝ V(tuple xs) : A) = V(xs i) := by
  rw [read,Audit.act,Audit.act,Algebra.c_apply,Algebra.identity_apply,tuple_at,project_at]

theorem select_tuple (u : Fin n → Fin m) (xs : Fin m → Term) :
    (Algebra.denote (select u) : Audit.Open) ⬝ Algebra.denote (tuple xs) =
      Algebra.denote (tuple (xs ∘ u)) := by
  apply Audit.open_base.ext
  intro k
  rw [select_at,tuple_at,rename_at,tuple_at]
  rfl

end Hstar.Observation.Completion.Reflection.Work.Action
