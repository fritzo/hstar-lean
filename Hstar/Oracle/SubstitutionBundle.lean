module

public import Hstar.Oracle.SubstitutionRules
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.ActionTable

/-! # Conservative Horn rules for recognizing precomposition -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Work.Reindex
open Variance
open scoped Algebra
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
variable {s : Bundle} {e f g h r t u x y : Term}

variable (d : Direct.equations ⊆ s)
include d

theorem preserves (f : Term) : Proves s (.eq (lhs (pre f)) (rhs (pre f))) := by
  apply Direct.basic d
  apply Delta.red.beta
  apply Audit.open_base.ext
  intro a
  apply Audit.open_base.ext
  intro b
  apply Audit.open_base.ext
  intro z
  rw [lhs,rhs,Audit.compose,Audit.compose,post_at,pre_at (pre f),Audit.compose,
    pre_at f,Algebra.s_apply,Algebra.s_apply,pre_at,pre_at]

def rules : Bundle := [
  one fun f => ⟨[],.eq (lhs (pre f)) (rhs (pre f))⟩,
  one fun v => ⟨[.eq (v ◆ K) K,.eq (lhs v) (rhs v)],.eq v (recover v)⟩]

theorem eliminate : Signed.Conservative s rules := by
  apply Signed.iff_local.mpr
  intro c i σ l a p
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl
  · cases p with
    | reverse _ k _ => cases k
    | forward =>
      simp only [Signed.Local,one,List.map_nil,List.append_nil]
      exact preserves d _
  cases p with
  | reverse _ k _ => cases k
  | forward =>
    apply reconstruct (fun _ j => List.mem_append_left _ (d j))
    · exact Signed.given s (.head _)
    exact Signed.given s (.tail _ (.head _))

omit d in
theorem certified : Certified rules :=
  (eliminate (s := Action.theory) (fun _ i => List.mem_append_left _ i)).certified Action.sound

end Hstar.Observation.Completion.Reflection.Work.Reindex
