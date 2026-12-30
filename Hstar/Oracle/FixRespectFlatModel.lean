module

public import Hstar.Oracle.FixRespectFlat
public import Hstar.Oracle.FlatModel
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.FixRespectModel

/-! # The single premise also guarantees a well-formed guard
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FixRespect
open Shallow.Basis (concrete hd_pair tl_pair)
open Flat
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "S" => embed (Algebra.denote Term.s)
variable {p u v : Completion}

theorem guard_form (d : Form (test concrete p u v)) : Form p := by
  intro x
  obtain ⟨_,k⟩ := form_all_iff.mp d x x
  obtain ⟨P,_,i,_,_⟩ := decodes_push_iff.mp k
  rw [decodes_dot_iff,hd_pair] at i
  exact ⟨P,i⟩

private theorem call (u x t : Completion) :
    app (concrete.sub concrete.tl (concrete.dot u concrete.hd)) (pair x t) = app t (app u x) := by
  change app (app (app S _) _) _ = _
  rw [subs_apply]
  change app _ (app (comp u concrete.hd) _) = _
  rw [comp_apply,hd_pair,tl_pair]

theorem test_at (d : Form (test concrete p u v)) (t : Completion) :
    Holds (test concrete p u v) t ↔
      ∀ x, Holds p x → app t (app u x) = app t (app v x) := by
  unfold test at d ⊢
  rw [holds_all d]
  refine forall_congr' fun x => ?_
  rw [holds_push,holds_dot,hd_pair,holds_neg (Form.atom _ _),holds_atom,call,call,
    not_and,not_not]

theorem plain_valid : Plain concrete Seq Y := by
  intro p u v b step
  refine ⟨guard_form step.1,Form.atom _ _,?_⟩
  intro x hx
  rw [holds_atom]
  change app (comp (app Y b) u) x = app (comp (app Y b) v) x
  rw [comp_apply,comp_apply]
  refine least (P := Flat.Holds p) ?_ x hx
  intro t d
  apply (test_at step.1 _).mp
  exact (holds_dot _ _ t).mp (step.apply ((test_at step.1 t).mpr d))

end Hstar.Observation.Completion.Reflection.FixRespect
