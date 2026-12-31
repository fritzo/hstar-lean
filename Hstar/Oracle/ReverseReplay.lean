module

public import Hstar.Oracle.ReverseInvariant
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.MachineReplay

/-! # List reversal is involutive by two homomorphisms into one action -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Machines
open Work
open scoped Algebra
local infixl:70 " ▹ " => Term.app
local notation "C" => Term.c
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "B" => Term.b
local notation "L" => (Term.c ▹ Term.b)
local notation "D" => Variance.prepend
variable {s : Bundle} {d e f g h r t u x y : Term}

namespace Reverse
open TraceTest.Lists (revKey)

variable (p : Beta s)
include p

theorem left_square : Proves s (square left D update) := by
  apply p
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro a
  apply Audit.open_base.ext
  intro t
  apply Audit.open_base.ext
  intro h
  rw [Audit.compose,Audit.compose,Audit.act B,Audit.act L,Algebra.b_apply,pre_at,
    left_at,add_at,Algebra.b_apply,update_at,left_at]

theorem right_square : Proves s (square right D update) := by
  apply p
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro a
  apply Audit.open_base.ext
  intro t
  apply Audit.open_base.ext
  intro h
  rw [Audit.compose,Audit.compose,Audit.act B,Audit.act L,Algebra.b_apply,pre_at,
    right_at,update_at,right_at,dual,Audit.compose]
  apply Audit.open_base.ext
  intro u
  apply Audit.open_base.ext
  intro z
  rw [pre_at,Algebra.c_apply,add_at,pre_at,pre_at,pre_at,Algebra.c_apply]

theorem initial : Proves s (.eq (left ▹ K) (right ▹ K)) := by
  apply p
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro h
  rw [Audit.act,Audit.act right,left_at,right_at,Algebra.k_apply]
  apply Audit.open_base.ext
  intro u
  apply Audit.open_base.ext
  intro z
  rw [Algebra.identity_apply,pre_at,Algebra.c_apply,Algebra.k_apply]

theorem decode_left : Proves s (.eq (finish ◆ left) (revKey ◆ revKey)) := by
  apply p
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro t
  apply Audit.open_base.ext
  intro z
  apply Audit.open_base.ext
  intro h
  rw [Audit.compose,Audit.compose,finish_at,left_at,rev_at,rev_at]
  suffices hh : ∀ h : Audit.Open, (Algebra.denote B : Audit.Open) ⬝ Algebra.denote dual ⬝ h =
      Algebra.denote B ⬝ Algebra.denote L ⬝ (Algebra.denote B ⬝ Algebra.denote L ⬝ h) by
    rw [hh]
  intro v
  apply Audit.open_base.ext
  intro x
  rw [Algebra.b_apply,Algebra.b_apply,Algebra.b_apply,dual,Audit.compose]

theorem decode_right : Proves s (.eq (finish ◆ right) I) := by
  apply p
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro t
  apply Audit.open_base.ext
  intro z
  apply Audit.open_base.ext
  intro h
  rw [Audit.compose,finish_at,right_at,pre_at,Algebra.identity_apply,Algebra.c_apply,
    Algebra.identity_apply]

def goal := Claim.eq (observer D K ▹ (revKey ◆ revKey)) (observer D K ▹ I)

theorem replay (w : forSource D ⊆ s) : Proves s goal :=
  .trans (.ap (.refl _) (.symm (decode_left p)))
    (.trans (invariant p w (left_square p) (right_square p) (initial p) finish)
      (.ap (.refl _) (decode_right p)))

omit p in
theorem original {b : Bool} (k : Detector.Supports b s) : Proves s goal :=
  erase k D fun _ u w => replay u w

omit p in
theorem checked (b : Bool) : Proves (Detector.theory b) goal :=
  original (Detector.supports b)

end Reverse

end Hstar.Observation.Completion.Reflection.FirstOrder.Machines
