module

public import Hstar.Oracle.TwinSequents
public import Hstar.Oracle.FixRespectFlat
import Hstar.Oracle.FixRespectModel
import Hstar.Oracle.CompletedOrder

/-! # The fixed point comparison rule survives the direct square
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Twin
open Shallow.Basis (concrete)
open FixRespect (test Plain)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "S" => embed (Algebra.denote Term.s)
variable {p u v : Completion}

theorem guard_form (d : Form (test concrete p u v)) : Form p := by
  intro x
  obtain ⟨_,k⟩ := form_all_iff.mp d x x
  obtain ⟨P,_,i,_,_⟩ := decodes_push_iff.mp k
  rw [decodes_dot_iff,hd_pair] at i
  exact ⟨P,i⟩

theorem at_pair (u : Completion) (x t : Two) :
    act (concrete.sub concrete.tl (concrete.dot u concrete.hd)) (mk x t) = call t (act u x) := by
  funext i
  change app (app (app S _) _) (pair (x i) (t i)) = _
  rw [subs_apply]
  change app _ (app (comp u concrete.hd) _) = _
  rw [comp_apply,Shallow.Basis.hd_pair,Shallow.Basis.tl_pair]
  rfl

theorem test_at (d : Form (test concrete p u v)) (t : Two) :
    Holds (test concrete p u v) t ↔
      ∀ x, Holds p x → call t (act u x) = call t (act v x) := by
  unfold test at d ⊢
  rw [holds_all d]
  refine forall_congr' fun x => ?_
  rw [holds_push,holds_dot,hd_pair,holds_neg (Form.atom _ _),holds_atom,at_pair,at_pair,
    not_and,not_not]

theorem plain_valid : Plain concrete Seq Y := by
  intro p u v b step
  refine ⟨guard_form step.1,Form.atom _ _,?_⟩
  intro x hx
  rw [holds_atom,dot_at,dot_at]
  let selected := fun z => ∃ e i, Holds p e ∧ e i = z
  funext i
  apply FixRespect.least (P := selected) (u := u) (v := v) (b := b) _ (x i) ⟨x,i,hx,rfl⟩
  intro t d
  rintro _ ⟨e,j,h,rfl⟩
  let diag : Two := fun _ => t
  have k : Holds (test concrete p u v) diag := by
    apply (test_at step.1 _).mpr
    intro z l
    exact funext fun i => d (z i) ⟨z,i,l,rfl⟩
  exact congrFun ((test_at step.1 _).mp ((holds_dot _ _ _).mp (step.apply k)) e h) j

end Twin

end Hstar.Observation.Completion.Reflection
