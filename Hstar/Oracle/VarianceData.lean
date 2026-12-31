module

public import Hstar.Oracle.VarianceReplay
import Hstar.Oracle.AuditPrograms

/-! # Finite fold programs and constructor equations -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Variance
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "B" => Term.b
local notation "C" => Term.c
variable {s : Bundle} {x y f g h : Term}

local notation "S" => Term.s

def cons (a : Term) := post (S ▹ (C ▹ I ▹ a))
def succ := post (S ▹ I)
def fork (t u : Term) := S ▹ (post S ▹ (succ ▹ t)) ▹ u

inductive Tree where
  | leaf
  | fork (t u : Tree)
  deriving DecidableEq, Repr

def Tree.reflect : Tree → Tree
  | .leaf => .leaf
  | .fork t u => .fork u.reflect t.reflect

def tree : Tree → Term
  | .leaf => K
  | .fork t u => fork (tree t) (tree u)

def number : Nat → Term
  | 0 => K
  | n + 1 => succ ▹ number n

def list {α : Type*} (e : α → Term) : List α → Term
  | [] => K
  | a :: xs => cons (e a) ▹ list e xs

def vector {α : Type*} {n : Nat} (e : α → Term) (xs : Vector α n) : Term :=
  list e xs.toList

open scoped Algebra
variable {A : Type} [CombinatoryAlgebra A]
local notation "V(" t ")" => (Algebra.denote t : A)

theorem cons_at (a t : Term) (u v : A) :
    V(cons a ▹ t) ⬝ u ⬝ v = v ⬝ V(a) ⬝ (V(t) ⬝ u ⬝ v) := by
  rw [Audit.act,cons,post_at,Audit.act,Algebra.s_apply,Audit.act,Audit.act,
    Algebra.c_apply,Algebra.identity_apply]

theorem succ_at (t : Term) (u v : A) :
    V(succ ▹ t) ⬝ u ⬝ v = v ⬝ (V(t) ⬝ u ⬝ v) := by
  rw [Audit.act,succ,post_at,Audit.act,Algebra.s_apply,Algebra.identity_apply]

theorem fork_at (t w : Term) (u v : A) :
    V(fork t w) ⬝ u ⬝ v = v ⬝ (V(t) ⬝ u ⬝ v) ⬝ (V(w) ⬝ u ⬝ v) := by
  rw [fork,Audit.act,Audit.act,Algebra.s_apply,Audit.act (post S),post_at,Algebra.s_apply,succ_at]

variable (d : Direct.equations ⊆ s)
include d

theorem nil (f : Term) : Proves s (.eq (slot 1 f ▹ K) K) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro u
  apply Audit.open_base.ext
  intro v
  rw [Audit.act,second_at,Algebra.k_apply,Algebra.k_apply]

theorem map_cons (f a t : Term) :
    Proves s (.eq (map f ▹ (cons a ▹ t)) (cons (f ▹ a) ▹ (map f ▹ t))) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro u
  apply Audit.open_base.ext
  intro v
  rw [Audit.act,map,second_at,cons_at,cons_at,Audit.act (slot 1 _),second_at,pre_at]
  rfl

theorem length_cons (a t : Term) :
    Proves s (.eq (length ▹ (cons a ▹ t)) (succ ▹ (length ▹ t))) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro u
  apply Audit.open_base.ext
  intro v
  rw [Audit.act,length,second_at,cons_at,succ_at,Audit.act (slot 1 _),second_at,Algebra.k_apply]

theorem mirror_fork (t w : Term) :
    Proves s (.eq (mirror ▹ fork t w) (fork (mirror ▹ w) (mirror ▹ t))) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro u
  apply Audit.open_base.ext
  intro v
  rw [Audit.act,mirror,second_at,fork_at,fork_at,Audit.act (slot 1 _) w,
    Audit.act (slot 1 _) t,second_at,second_at,Algebra.c_apply]

end Hstar.Observation.Completion.Reflection.Work.Variance
