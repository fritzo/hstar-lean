module

public import Hstar.Oracle.ActionTuples
import Hstar.Oracle.AuditPrograms

/-! # Unrestricted equations for substitution and tuple laws -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Action
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
variable {m n l : ℕ} {s : Bundle}

open scoped Algebra
open Variance
variable (d : Direct.equations ⊆ s)
include d

theorem identity (n : ℕ) : Proves s (.eq (select (id : Fin n → Fin n)) I) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro t
  apply Audit.open_base.ext
  intro k
  rw [select_at,Algebra.identity_apply]
  apply congrArg (t ⬝ ·)
  apply ext n
  intro xs
  rw [rename_at]
  rfl

theorem compose (u : Fin n → Fin m) (v : Fin m → Fin l) :
    Proves s (.eq (select u ◆ select v) (select (v ∘ u))) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro t
  apply Audit.open_base.ext
  intro k
  rw [Audit.compose,select_at,select_at,select_at]
  apply congrArg (t ⬝ ·)
  apply ext l
  intro xs
  rw [rename_at,rename_at,rename_at]
  rfl

theorem coordinate (i : Fin n) (u : Fin n → Fin m) :
    Proves s (.eq (read i ◆ select u) (read (u i))) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro t
  simp only [Audit.compose,read,Audit.act,Algebra.c_apply,Algebra.identity_apply,select_at]
  apply congrArg (t ⬝ ·)
  apply ext m
  intro xs
  rw [rename_at,project_at,project_at]
  rfl

theorem permute (u : Fin n → Fin m) (xs : Fin m → Term) :
    Proves s (.eq (select u ▹ tuple xs) (tuple (xs ∘ u))) :=
  Direct.basic d (Delta.red.beta (by rw [Audit.act]; exact select_tuple ..))

theorem component (i : Fin n) (xs : Fin n → Term) :
    Proves s (.eq (read i ▹ tuple xs) (xs i)) :=
  Direct.basic d (Delta.red.beta (by rw [Audit.act,read_at]))

end Hstar.Observation.Completion.Reflection.Work.Action
