module

public import Hstar.Oracle.AnnihilatorPrinciple
public import Hstar.Oracle.PolarMeaning
public import Hstar.Oracle.FlatValidity
import Hstar.Oracle.FlatRelated
import Hstar.Oracle.FlatSound
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.PolarModel

/-! # The annihilator clause is valid for arbitrary environments
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Annihilator
open LocalData (evaluate evaluateDot Syntax)
open Reflection.Finite (Alphabet)
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open LocalJoin (allQ form_univ holds_univ)
open Double (zero zero_at zero_form tail_at)
open Semantic (imp form_imp holds_imp form_both holds_both)
local infixl:70 " ◁ " => app
local infixr:60 " ◆ " => concrete.dot
local notation "H" => concrete.hd
local notation "T" => concrete.tl
local notation "BOT" => embed (⊥ : Behavior)
def row := zero (H ◆ T) H
def skip := concrete.lift (T ◆ T)
def tests (q : Completion) := allQ (imp (q ◆ skip) row)
def name (q : Completion) := allQ (Semantic.both row (tests q))

theorem drop_at (y f p e : Completion) : skip ◁ (pair y (pair f (pair p e))) = pair y e := by
  rw [skip,Basis.lift,push_at,hd_pair]
  change pair y (Completion.comp (Completion.comp _ _) _ ◁ _) = _
  rw [comp_apply,tl_pair,comp_apply,tl_pair,tl_pair]

theorem row_at (y f e : Completion) : Holds row (pair y (pair f e)) ↔ f ◁ y = BOT := by
  rw [row,zero_at,tail_at,hd_pair]

theorem row_form : Form row := zero_form _ _

variable {q : Completion} (hq : Form q)
include hq in
theorem tests_form : Form (tests q) := form_univ (form_imp (hq.pull _) row_form)

include hq in
theorem name_at (p e : Completion) :
    Holds (name q) (pair p e) ↔
      ∀ f, p ◁ f = BOT ↔ Polar.vanish (fun x => Holds q (pair x e)) f := by
  rw [name,holds_univ (form_both row_form (tests_form hq))]
  apply forall_congr'
  intro f
  rw [holds_both row_form (tests_form hq),row_at,tests,holds_univ (form_imp (hq.pull _) row_form)]
  simp only [holds_imp (hq.pull _) row_form,holds_dot,drop_at,row_at,Polar.vanish]

variable {a : Alphabet} (h : a.OrbitValid)
local notation "B" => Sequent.basis (Syntax a)
local notation "ev" => evaluate h

theorem evaluate_formula (q : Syntax a) : ev (formula a q) = name (ev q) := by
  simp only [formula,evaluate_all,evaluate_negative,eval_implies,evaluate_push,evaluateDot,
    evaluate_atom,eval_ap,Annihil.skip,Basis.lift,eval_tl,eval_hd,eval_sub,
    show ev (B).bot = BOT from DataTerms.value_bot]
  rfl

theorem sets : Sets a (valid h) := by
  intro q i
  rw [valid,evaluate_all,evaluate_formula,eval_failure]
  have f := form_univ (form_both row_form (tests_form i.1))
  refine ⟨f.all,Form.atom _ _,fun e k => ?_⟩
  let P := fun x => Holds (ev q) (pair x e)
  have j := (name_at i.1 (Polar.hull P) e).mpr (Polar.zero P)
  exact ((holds_all f.all e).mp k _ j).elim

theorem model : Core a (valid h) :=
  ⟨(sound_rules h).toSteps,sets h,Double.apart h,Pairs.of_plain (sound_fixed h)⟩

end Annihilator

end Flat

end Hstar.Observation.Completion.Reflection
