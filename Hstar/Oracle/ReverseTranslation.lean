module

public import Hstar.Oracle.VarianceTranslation
import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.MachineReplay
public import Hstar.Oracle.ReverseLists
import Hstar.Oracle.ReverseInvariant

/-! # Replaying Lean list reversal with just the conversion equations -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Machines
open Work
open scoped Algebra
variable {s : Bundle} {d e f g h r t u x y : Term}

namespace Reverse
open TraceTest.Lists (revKey)
open Variance (Computes list cons_at)

local notation "V(" t ")" => (Algebra.denote t : Audit.Open)
variable {α : Type*} (enc : α → Term)

theorem append (l m : List α) (z h : Audit.Open) :
    V(list enc (l ++ m)) ⬝ z ⬝ h = V(list enc l) ⬝ (V(list enc m) ⬝ z ⬝ h) ⬝ h := by
  induction l with
  | nil => rw [List.nil_append,list,Algebra.k_apply]
  | cons a l ih => rw [List.cons_append,list,cons_at,ih,list,cons_at]

theorem translated (p : Beta s) : Computes s (list enc) (list enc) revKey List.reverse := by
  intro l
  apply p
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro z
  apply Audit.open_base.ext
  intro h
  rw [Audit.act,rev_at]
  induction l generalizing z with
  | nil => rw [List.reverse_nil,list,Algebra.k_apply,Algebra.k_apply,Algebra.identity_apply]
  | cons a l ih =>
    rw [List.reverse_cons,append,list,cons_at,Algebra.b_apply,pre_at,ih,list,cons_at,
      list,Algebra.k_apply]

end Reverse

end Hstar.Observation.Completion.Reflection.FirstOrder.Machines
