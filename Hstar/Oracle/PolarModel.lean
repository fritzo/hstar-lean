module

public import Hstar.Oracle.PolarMeaning
public import Hstar.Oracle.PolarPrinciple
import Hstar.Oracle.FlatRelated
import Hstar.Oracle.FlatSound
public import Hstar.Oracle.FlatValidity
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.UniversalModel

/-! # Soundness of separation and double orthogonality on all completed programs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Double
open LocalData (evaluate evaluateDot evaluateBin Syntax tags_valid)
open Reflection.Finite (Alphabet)
open Shallow.Basis (concrete bin_at)
open LocalJoin (allQ form_univ)
open Generation (box box_at)
variable {a : Alphabet} (h : a.OrbitValid)
local notation "ev" => evaluate h
local notation "B" => Sequent.basis (Syntax a)
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

theorem evaluate_formula (q : Syntax a) :
    ev (formula a q) = allQ (Semantic.both (ev (member a boxed)) (polar (ev q))) := by
  simp only [formula,evaluate_all,evaluate_negative,eval_implies,evaluate_push,evaluateDot,
    evaluate_atom,eval_ap,Hull.skip,Basis.lift,eval_tl,eval_hd,eval_sub,
    show ev (B).bot = BOT from DataTerms.value_bot]
  rfl

theorem sets : Sets a (valid h) := by
  intro q i
  rw [valid,evaluate_all,evaluate_formula,eval_failure]
  have m : Form (ev (member a boxed)) := by
    simp only [member,evaluate_atom]
    exact Form.atom _ _
  have f := form_univ (Semantic.form_both m (closed_form i.1))
  refine ⟨f.all,Form.atom _ _,fun e k => ?_⟩
  let P := fun x => Holds (ev q) (pair x e)
  let p := Polar.hull P
  have j := (row_at i.1 m p e (fun x => contains_at h x p e)).mpr (Polar.names P)
  exact ((holds_all f.all e).mp k p j).elim

theorem apart : valid h (premise a) (conclusion a) := by
  simp only [valid,premise,conclusion,evaluate_push,evaluate_atom,evaluate_negative]
  refine ⟨(Form.atom _ _).push (Form.atom _ _).neg,Form.atom _ _,fun e i => ?_⟩
  rw [holds_push,holds_neg (Form.atom _ _),holds_atom,holds_atom] at i
  rw [holds_atom]
  simp only [evaluateBin,bin_at,evaluateDot,eval_hd,eval_tl,comp_apply,
    show ev (B).ci = box from Finite.run_ci (tags_valid h)] at i
  simp only [eval_sub,sub_at,eval_ap,eval_hd,show ev (B).k = K from rfl,k_apply,
    show ev (B).bot = BOT from DataTerms.value_bot,show ev (B).top = TOP from Merge.value_top]
  apply Polar.collapse _ i.2
  intro f
  have j := congrArg (fun z => app z f) i.1
  change app (Completion.comp _ _) _ = app (Completion.comp _ _) _ at j
  rwa [comp_apply,comp_apply,box_at,box_at] at j

theorem model : Core a (valid h) :=
  ⟨(sound_rules h).toSteps,sets h,apart h,Pairs.of_plain (sound_fixed h)⟩

end Double

end Flat

end Hstar.Observation.Completion.Reflection
