module

import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.Variance
import Hstar.Oracle.VarianceReplay

/-! # Testing whether a program is a substitution by two short equations -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Reindex
open Variance
open scoped Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "S" => Term.s
variable {s : Bundle} {e f g h r t u x y : Term}

def lhs (u : Term) := post u ◆ S
def rhs (u : Term) := pre u ◆ (S ◆ u)
def recover (u : Term) := pre (u ▹ I)

/-- Supply a constant program as the first argument and identity as the second. -/
def sectionAt (v : Term) := C ▹ I ▹ I ◆ v ◆ K

variable (d : Direct.equations ⊆ s)
include d

theorem decode_left (u : Term) :
    Proves s (.eq (sectionAt (lhs u)) u) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro f
  rw [sectionAt,lhs,Audit.compose,Audit.act,Audit.act,Algebra.c_apply,Algebra.identity_apply,
    Audit.compose,Audit.compose,post_at]
  apply congrArg (_ ⬝ ·)
  apply Audit.open_base.ext
  intro x
  rw [Algebra.s_apply,Algebra.k_apply,Algebra.identity_apply]

def feed (u v : Term) := (C ▹ S ▹ (u ▹ I)) ◆ v
theorem decode_right (u : Term) :
    Proves s (.eq (sectionAt (rhs u)) (feed u (u ◆ K))) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro f
  apply Audit.open_base.ext
  intro x
  rw [sectionAt,rhs,Audit.compose,Audit.act,Audit.act,Algebra.c_apply,
    Algebra.identity_apply,Audit.compose,Audit.compose,pre_at,Audit.compose,Algebra.s_apply,
    feed,Audit.compose,Audit.act,Audit.act C,Algebra.c_apply,Algebra.s_apply,
    Audit.compose,Audit.act]

theorem finish (u : Term) :
    Proves s (.eq (feed u K) (recover u)) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro f
  apply Audit.open_base.ext
  intro x
  rw [feed,recover,Audit.compose,Audit.act,Audit.act C,Algebra.c_apply,Algebra.s_apply,
    Algebra.k_apply,pre_at]

theorem reconstruct (k : Proves s (.eq (u ◆ K) K)) (a : Proves s (.eq (lhs u) (rhs u))) :
    Proves s (.eq u (recover u)) := by
  have z : Proves s (.eq (sectionAt (lhs u)) (sectionAt (rhs u))) :=
    Variance.comp (.refl _) (Variance.comp a (.refl _))
  have p : Proves s (.eq (feed u (u ◆ K)) (feed u K)) :=
    Variance.comp (.refl _) k
  exact .trans (.symm (decode_left d u)) (.trans z (.trans (decode_right d u)
    (.trans p (finish d u))))

end Hstar.Observation.Completion.Reflection.Work.Reindex
