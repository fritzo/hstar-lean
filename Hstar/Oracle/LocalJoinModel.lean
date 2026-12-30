module

public import Hstar.Oracle.LocalJoinMeaning
public import Hstar.Oracle.EnvelopePrinciple
import Hstar.Oracle.FlatRelated
import Hstar.Oracle.FlatSound
public import Hstar.Oracle.FlatValidity
import Hstar.Oracle.SwitchModel

/-! # An unparameterized existence rule for every formed query
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace LocalJoin
open LocalData (evaluate evaluateDot Syntax)
open Reflection.Finite (Alphabet)
open Shallow.Basis (concrete)
variable {a : Alphabet} (h : a.OrbitValid)
local notation "ev" => evaluate h

theorem evaluate_formula (q : Syntax a) :
    ev (formula a q) = allQ (row (ev (member a .j)) (ev q)) := by
  simp only [formula,evaluate_all,evaluate_negative,eval_implies,evaluate_push,evaluateDot,
    evaluate_atom,eval_ap,Hull.skip,Basis.lift,eval_tl,eval_hd]
  rfl

theorem sets : Sets a (valid h) := by
  intro q i
  rw [valid,evaluate_all,evaluate_formula,eval_failure]
  have m : Form (ev (member a .j)) := by
    simp only [member,evaluate_atom]
    exact Form.atom _ _
  have f := form_univ (row_form i.1 m)
  refine ⟨f.all,Form.atom _ _,fun e k => ?_⟩
  let P := fun x => Holds (ev q) (pair x e)
  let p := Envelope.hull P
  have j := (row_at i.1 m p e (fun x => Native.member_iff h x p e)).mpr (Envelope.names P)
  exact ((holds_all f.all e).mp k p j).elim

theorem model : Core a (valid h) :=
  ⟨(sound_rules h).toSteps,sets h,Pairs.of_plain (sound_fixed h)⟩

end LocalJoin

end Flat

end Hstar.Observation.Completion.Reflection
