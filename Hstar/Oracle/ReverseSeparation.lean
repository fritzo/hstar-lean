module

public import Hstar.Oracle.ReverseReplay
public import Hstar.Oracle.SpineOrder
import Hstar.Oracle.AuditPrograms

/-! # Two finite experiments reject unrestricted involutivity -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Machines
open Work
open scoped Algebra
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
variable {s : Bundle} {d e f g h r t u x y : Term}

namespace Reverse
open TraceTest.Lists (revKey)
local notation "TOP" => Term.top
local notation "BOT" => Term.bottom

/-- The same argument sequence works with the final two colors exchanged. -/
def probe (x y : Term) := [K ▹ (K ▹ K), I, I, K ▹ I, I, K ▹ x, y]

variable (p : Beta s)
include p

theorem twice (x y : Term) :
    Proves s (.eq (Development.spine (revKey ◆ revKey) (probe x y)) x) := by
  apply p
  apply Delta.red.beta
  simp only [probe,Development.spine,List.foldl_cons,List.foldl_nil,
    Audit.act,Audit.compose,rev_at,Algebra.k_apply,
    Algebra.identity_apply]

theorem once (x y : Term) :
    Proves s (.eq (Development.spine I (probe x y)) y) := by
  apply p
  apply Delta.red.beta
  simp only [probe,Development.spine,List.foldl_cons,List.foldl_nil,
    Audit.act,Algebra.k_apply,Algebra.identity_apply]

theorem apart (d : Spine.rules ⊆ s) :
    Proves s (.nle (revKey ◆ revKey) I) ∧ Proves s (.nle I (revKey ◆ revKey)) := by
  have k : Proves s (.nle TOP BOT) :=
    .fire (d (.tail _ (.tail _ (.tail _ (.head _))))) (fun _ => K) (fun _ h => nomatch h)
  exact ⟨Spine.strip d (probe TOP BOT) (.nle k (.symm (twice p ..)) (.symm (once p ..))),
    Spine.strip d (probe BOT TOP) (.nle k (.symm (once p ..)) (.symm (twice p ..)))⟩

omit p in
theorem joint (b : Bool) :
    let t := Detector.theory b ++ Spine.rules
    Certified t ∧ Proves t goal ∧ Proves t (.nle (revKey ◆ revKey) I) ∧
      Proves t (.nle I (revKey ◆ revKey)) := by
  have j : Detector.theory b ⊆ Detector.theory b ++ Spine.rules :=
    fun _ i => List.mem_append_left _ i
  exact ⟨(Detector.sound _).append Spine.certified,Signed.lift j (checked b),
    apart (base (List.Subset.trans (Detector.supports b).core j))
      (fun _ i => List.mem_append_right _ i)⟩

end Reverse

end Hstar.Observation.Completion.Reflection.FirstOrder.Machines
