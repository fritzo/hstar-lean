module

public import Hstar.Oracle.FiniteArguments
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.Variance

/-! # Finite substitution of arguments by positions -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
open scoped Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "C" => Term.c
variable {A : Type} [CombinatoryAlgebra A] {m n l : ℕ}
local notation "V(" t ")" => (Algebra.denote t : A)

open Variance (pre)

/-- Each entry selects an input. Repetition and omission are allowed. -/
def columns (m : ℕ) (is : List (Fin m)) (t : Term) :=
  is.foldl (fun v i => (C ▹ distribute m ▹ project m i) ◆ v) t

theorem columns_at (is : List (Fin m)) (t : Term) (k : A) (xs : Fin m → A) :
    feed (V(columns m is t) ⬝ k) xs =
      is.foldl (fun v i => v ⬝ xs i) (feed (V(t) ⬝ k) xs) := by
  induction is generalizing t with
  | nil => rfl
  | cons i is ih =>
    change feed (V(columns m is ((C ▹ distribute m ▹ project m i) ◆ t)) ⬝ k) xs = _
    rw [ih,Audit.compose,Audit.act (C ▹ _),Audit.act C,Algebra.c_apply,distribute_at,
      project_at,List.foldl_cons]

def rename (u : Fin n → Fin m) := columns m (List.ofFn u) (constant m)

theorem rename_at (u : Fin n → Fin m) (k : A) (xs : Fin m → A) :
    feed (V(rename u) ⬝ k) xs = feed k (xs ∘ u) := by
  rw [rename,columns_at,constant_at,feed,← List.map_ofFn,List.foldl_map]

/-- Act on data, contravariantly in the renaming. -/
def select (u : Fin n → Fin m) := pre (rename u)

theorem select_at (u : Fin n → Fin m) (x k : A) :
    V(select u) ⬝ x ⬝ k = x ⬝ (V(rename u) ⬝ k) :=
  Variance.pre_at ..

end Hstar.Observation.Completion.Reflection.Work.Action
