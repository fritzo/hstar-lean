module

public import Hstar.Oracle.ParametricRequest
import Hstar.Oracle.FlatSound
import Hstar.Oracle.FlatRelated
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FlatValidity
import Hstar.Oracle.ParametricMeaning
import Hstar.Oracle.SwitchModel

/-! # Soundness of the one-variable comprehension rule
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Uniform
open LocalData (Syntax evaluate evaluateDot)
open Reflection.Finite (Alphabet)
open Shallow.Basis (concrete hd_pair tl_pair push_at)
variable {a : Alphabet} (h : a.OrbitValid)
local notation "ev" => evaluate h
local notation "H" => concrete.hd
local notation "T" => concrete.tl
local infixr:60 " ◆ " => concrete.dot
local infixl:70 " ◁ " => app
local notation "s" => concrete.lift (T ◆ T ◆ T)

theorem eval_skip : ev (skip a) = s := by
  simp only [skip,Shallow.Basis.lift,evaluate_push,evaluateDot,eval_hd,eval_tl]
  rfl

theorem drop_at (x y e : Completion) :
    s ◁ (pair x (pair y e)) = pair x (T ◁ (T ◁ e)) := by
  rw [Basis.lift,push_at,hd_pair]
  change pair x (Completion.comp (Completion.comp _ (Completion.comp _ _)) _ ◁ _) = _
  rw [comp_apply,tl_pair,comp_apply,comp_apply,tl_pair]

theorem sets (q : Syntax a) (j : valid h q q) :
    valid h (request a q) (failure (Syntax a)) := by
  rw [valid,request,evaluate_all,evaluate_all,evaluate_negative,eval_implies,
    evaluate_push,eval_implies,eval_implies,evaluateDot,eval_skip,eval_failure]
  have hm : Form (ev (member a .j)) := by
    simp only [member,evaluate_atom]
    exact Form.atom _ _
  have t := j.1.pull s
  have both := Semantic.form_both hm t
  have u := Semantic.form_imp form both
  refine ⟨u.neg.all.all,Form.atom _ _,fun e i => ?_⟩
  obtain ⟨y,hy⟩ := direct (H ◁ e) (H ◁ (T ◁ e)) (fun x => Holds (ev q) (pair x (T ◁ (T ◁ e))))
  exfalso
  apply (holds_all u.neg.all.all e).mp i y
  rw [holds_all u.neg.all]
  intro x
  rw [holds_neg u,not_not,Semantic.holds_imp form both,Semantic.holds_both hm t,
    holds_dot,drop_at,Native.member_iff,holds]
  exact hy x

theorem model : Core a (valid h) :=
  ⟨sound_rules h,sets h,sound_fixed h⟩

end Uniform

end Flat

end Hstar.Observation.Completion.Reflection
